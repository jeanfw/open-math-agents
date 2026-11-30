import OMAStatements.S_mo_250944

namespace OMA.W_mo_250944

open scoped InnerProductSpace

theorem part1 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X) :
    (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
        ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
          ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
            ∀ z : F, ‖P z‖ ≤ ‖z‖ := by
  constructor
  · rintro ⟨x, hx, h⟩
    let f : X →ₗ.[ℝ] E := ⟨E, LinearMap.id⟩
    have hxd : x ∉ f.domain := hx
    let g := f.supSpanSingleton x 0 hxd
    have hgd : g.domain = E ⊔ Submodule.span ℝ {x} := rfl
    have key : ∀ (y : X) (hy : y ∈ E) (a : ℝ) (hz : y + a • x ∈ g.domain),
        g.toFun ⟨y + a • x, hz⟩ = ⟨y, hy⟩ := by
      intro y hy a hz
      have := LinearPMap.supSpanSingleton_apply_mk f x (0 : E) hxd y hy a
      rw [smul_zero, add_zero] at this
      exact this
    refine ⟨g.domain, ?_, ?_, g.toFun, ?_, ?_⟩
    · rw [hgd]; exact le_sup_left
    · intro hF
      apply hx
      rw [← hF, hgd]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    · rintro ⟨y, hy⟩
      have hz : y + (0:ℝ) • x ∈ g.domain := by
        rw [hgd]; simpa using Submodule.mem_sup_left hy
      have := key y hy 0 hz
      convert this using 2
      apply Subtype.ext
      simp
    · rintro ⟨z, hz⟩
      have hz' := hz
      rw [hgd, Submodule.mem_sup] at hz'
      obtain ⟨y, hy, w, hw, rfl⟩ := hz'
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [key y hy a hz]
      exact h y hy a
  · rintro ⟨F, hEF, hne, P, hP, hc⟩
    have : ∃ z ∈ F, z ∉ E := by
      by_contra hcon
      push Not at hcon
      exact hne (le_antisymm hcon hEF)
    obtain ⟨z, hz, hzE⟩ := this
    refine ⟨z - (P ⟨z, hz⟩ : X), ?_, ?_⟩
    · intro hx
      apply hzE
      have := E.add_mem hx (P ⟨z, hz⟩).2
      simpa using this
    · intro y hy a
      set w : F := Submodule.inclusion hEF ⟨y, hy⟩ +
        a • (⟨z, hz⟩ - Submodule.inclusion hEF (P ⟨z, hz⟩)) with hw
      have hPw : P w = ⟨y, hy⟩ := by
        rw [hw, map_add, map_smul, map_sub, hP, hP, sub_self, smul_zero, add_zero]
      have := hc w
      rw [hPw] at this
      exact this

theorem part2 (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (E : Submodule ℝ X) [FiniteDimensional ℝ E] (hE : E ≠ ⊤) :
      ∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  have h : Eᗮ ≠ ⊥ := by rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  refine ⟨x, fun hxE => hx0 (inner_self_eq_zero.mp (hx x hxE)), ?_⟩
  intro y hy a
  have h0 : ⟪y, a • x⟫_ℝ = 0 := by rw [inner_smul_right, hx y hy, mul_zero]
  have h1 := norm_add_sq_real y (a • x)
  rw [h0] at h1
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg y, norm_nonneg (y + a • x), sq_nonneg ‖a • x‖]

theorem part3 : ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∀ y : Fin 3 → ℝ, (∑ i, y i) = 0 → ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  rintro ⟨x, hx0, h⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
  simp only [Pi.zero_apply] at hi
  set m := ‖x‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg x
  have hle : ∀ j, |x j| ≤ m := fun j => by
    have := norm_le_pi_norm x j
    rwa [Real.norm_eq_abs] at this
  have hipos : 0 < |x i| := abs_pos.mpr hi
  set a : ℝ := -x i / (1 + m) ^ 2 with ha
  have hden : 0 < (1 + m) ^ 2 := by positivity
  have hsmall : ∀ j, |a * x j| < 1 := by
    intro j
    rw [ha, abs_mul, abs_div, abs_neg, abs_of_pos hden, div_mul_eq_mul_div, div_lt_one hden]
    nlinarith [hle i, hle j, abs_nonneg (x i), abs_nonneg (x j)]
  have hneg : a * x i < 0 := by
    have : a * x i = -(x i ^ 2 / (1 + m) ^ 2) := by rw [ha]; ring
    rw [this]
    have : 0 < x i ^ 2 / (1 + m) ^ 2 := div_pos (by positivity) hden
    linarith
  let y : Fin 3 → ℝ := fun j => if j = i then 2 else -1
  have hsum : ∑ j, y j = 0 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [y] <;> norm_num
  have h2 : (2 : ℝ) ≤ ‖y‖ := by
    have := norm_le_pi_norm y i
    simpa [y] using this
  have h3 : ‖y + a • x‖ < 2 := by
    rw [pi_norm_lt_iff (by norm_num)]
    intro j
    have hs := abs_lt.mp (hsmall j)
    rw [Real.norm_eq_abs, abs_lt]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, if_true]
      constructor <;> linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, if_neg hji]
      constructor <;> linarith
  have := h y hsum a
  linarith

end OMA.W_mo_250944

theorem OMA.solution : type_of% @OMA.S_mo_250944.main :=
  ⟨OMA.W_mo_250944.part1, fun X _ _ E _ hE => OMA.W_mo_250944.part2 X E hE, OMA.W_mo_250944.part3⟩
