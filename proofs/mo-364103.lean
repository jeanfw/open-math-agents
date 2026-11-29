import OMAStatements.S_mo_364103

/-!
Counterexample. Let `R = ℕ → ZMod 4`, `I = (2)` and `J` the ideal of finitely supported
functions with values in `{0, 2}`, so `J ≤ I` and `I ^ 2 = 0`.
* `I` is finitely presented: `R → I`, `r ↦ 2 r`, is onto with kernel `I`, which is principal.
* For `M = R ⧸ J`, the quotient `M ⧸ I M` is `R ⧸ I`, finitely presented for the same reason.
* `M` is not finitely presented: `J` would be finitely generated, but finitely many elements
  of `J` vanish at some common index `N`, while `J` contains a function with value `2` at `N`.
-/

namespace MO364103

abbrev R := ℕ → ZMod 4

def J : Submodule R R where
  carrier := {f | (∀ n, 2 * f n = 0) ∧ (Function.support f).Finite}
  zero_mem' := ⟨fun n => by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun n => ?_, (hf'.union hg').subset (Function.support_add f g)⟩
    simp [mul_add, hf n, hg n]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨fun n => ?_, hf'.subset ?_⟩
    · simp only [smul_eq_mul, Pi.mul_apply]
      rw [mul_left_comm, hf n, mul_zero]
    · intro n hn
      simp only [Function.mem_support, smul_eq_mul, Pi.mul_apply] at hn ⊢
      exact right_ne_zero_of_mul hn

def I : Ideal R := Ideal.span {2}

lemma mem_I {f : R} : f ∈ I ↔ ∀ n, 2 * f n = 0 := by
  constructor
  · intro hf n
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    have h : ∀ a : ZMod 4, 2 * (a * 2) = 0 := by decide
    exact h (a n)
  · intro hf
    refine Ideal.mem_span_singleton'.2 ⟨fun n => if f n = 0 then 0 else 1, ?_⟩
    funext n
    have h : ∀ x : ZMod 4, 2 * x = 0 → (if x = 0 then 0 else 1) * 2 = x := by decide
    exact h (f n) (hf n)

lemma J_le_I : J ≤ I := fun _ hf => mem_I.2 hf.1

lemma I_fg : (I : Submodule R R).FG := Submodule.fg_span_singleton 2

lemma nil : IsNilpotent I := by
  refine ⟨2, ?_⟩
  rw [I, Ideal.span_singleton_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  funext n
  show (2 : ZMod 4) ^ 2 = 0
  decide

instance fpI : Module.FinitePresentation R I := by
  let l : R →ₗ[R] I := (LinearMap.toSpanSingleton R R 2).codRestrict I
    (fun c => Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hl : Function.Surjective l := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx
    exact ⟨a, Subtype.ext ha⟩
  have hk : LinearMap.ker l = I := by
    ext f
    rw [LinearMap.mem_ker, mem_I, Subtype.ext_iff]
    show f * 2 = 0 ↔ _
    constructor
    · intro h n
      have := congrFun h n
      rw [mul_comm]
      exact this
    · intro h
      funext n
      have := h n
      rw [mul_comm] at this
      exact this
  exact Module.finitePresentation_of_surjective l hl (by rw [hk]; exact I_fg)

abbrev M := R ⧸ J

instance fpQ : Module.FinitePresentation R (M ⧸ (I • ⊤ : Submodule R M)) := by
  let l : R →ₗ[R] (M ⧸ (I • ⊤ : Submodule R M)) := (I • ⊤ : Submodule R M).mkQ ∘ₗ J.mkQ
  have hl : Function.Surjective l :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  have hmap : (I • ⊤ : Submodule R M) = Submodule.map J.mkQ I := by
    have h := Submodule.map_smul'' I (⊤ : Submodule R R) J.mkQ
    rw [Submodule.map_top, Submodule.range_mkQ] at h
    rw [← h]
    congr 1
    exact Ideal.mul_top I
  have hk : LinearMap.ker l = I := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hmap, Submodule.comap_map_mkQ]
    exact sup_eq_right.2 J_le_I
  exact Module.finitePresentation_of_surjective l hl (by rw [hk]; exact I_fg)

lemma notFP : ¬ Module.FinitePresentation R M := by
  intro h
  have hfg : (LinearMap.ker J.mkQ).FG :=
    Module.FinitePresentation.fg_ker J.mkQ (Submodule.mkQ_surjective J)
  rw [Submodule.ker_mkQ] at hfg
  obtain ⟨s, hs⟩ := hfg
  have hT : (⋃ x ∈ (s : Set R), Function.support x).Finite :=
    s.finite_toSet.biUnion (fun x hx => (hs ▸ Submodule.subset_span hx : x ∈ J).2)
  obtain ⟨N, hN⟩ := hT.infinite_compl.nonempty
  let K : Submodule R R :=
    { carrier := {f | f N = 0}
      zero_mem' := rfl
      add_mem' := by
        intro f g hf hg
        show f N + g N = 0
        rw [show f N = 0 from hf, show g N = 0 from hg, add_zero]
      smul_mem' := by
        intro c f hf
        show c N * f N = 0
        rw [show f N = 0 from hf, mul_zero] }
  have hsK : Submodule.span R (s : Set R) ≤ K := by
    refine Submodule.span_le.2 (fun x hx => ?_)
    by_contra hx0
    exact hN (Set.mem_biUnion hx hx0)
  have hg : Pi.single N (2 : ZMod 4) ∈ J := by
    refine ⟨fun n => ?_, (Set.finite_singleton N).subset ?_⟩
    · by_cases hn : n = N
      · subst hn
        rw [Pi.single_eq_same]
        decide
      · rw [Pi.single_eq_of_ne hn, mul_zero]
    · intro n hn
      by_contra hne
      exact hn (Pi.single_eq_of_ne hne _)
  have : (Pi.single N (2 : ZMod 4) : R) N = 0 := hsK (hs ▸ hg)
  rw [Pi.single_eq_same] at this
  exact absurd this (by decide)

end MO364103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364103.main) := fun h =>
  MO364103.notFP (h MO364103.R MO364103.I MO364103.M MO364103.nil MO364103.fpI MO364103.fpQ)
