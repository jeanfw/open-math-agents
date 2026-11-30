import OMAStatements.S_mo_218919

namespace OMA.Sol218919
open Matrix OMA.S_mo_218919

abbrev G (r : ℕ) := SpecialLinearGroup (Fin r) ℂ
abbrev M (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

lemma sym_zero {r : ℕ} (T : M r) (hT : Tᵀ = T) (h : ∀ v : Fin r → ℂ, v ⬝ᵥ T *ᵥ v = 0) :
    T = 0 := by
  have key : ∀ v w : Fin r → ℂ, v ⬝ᵥ T *ᵥ w = 0 := by
    intro v w
    have h1 := h (v + w)
    have h2 : w ⬝ᵥ T *ᵥ v = v ⬝ᵥ T *ᵥ w := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h v, h w, h2] at h1
    linear_combination h1 / 2
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  simpa using this

lemma exists_sqrt {r : ℕ} (S : M r) (hS : Sᵀ = S) (hd : S.det = 1) :
    ∃ g : M r, gᵀ * g = S := by
  have hsym : ∀ x y : Fin r → ℂ, toLinearMap₂' ℂ S x y = toLinearMap₂' ℂ S y x := by
    intro x y
    rw [toLinearMap₂'_apply', toLinearMap₂'_apply', dotProduct_mulVec, ← mulVec_transpose, hS,
      dotProduct_comm]
  have hQ : (QuadraticMap.associated (R := ℂ) S.toQuadraticForm').SeparatingLeft := by
    have hsep : (toLinearMap₂' ℂ S).SeparatingLeft :=
      LinearMap.separatingLeft_toLinearMap₂'_of_det_ne_zero' (by rw [hd]; exact one_ne_zero)
    intro x hx
    apply hsep x
    intro y
    have h := hx y
    rw [QuadraticMap.associated_apply, invOf_smul_eq_iff, smul_zero] at h
    have e1 : ∀ z, S.toQuadraticForm' z = toLinearMap₂' ℂ S z z := fun z => rfl
    rw [e1, e1, e1] at h
    simp only [map_add, LinearMap.add_apply, hsym y x] at h
    linear_combination h / 2
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_of_isAlgClosed _ hQ
  let A : Matrix (Fin (Module.finrank ℂ (Fin r → ℂ))) (Fin r) ℂ :=
    LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  have hA : Aᵀ * A = S := by
    have : S - Aᵀ * A = 0 := by
      apply sym_zero
      · rw [transpose_sub, transpose_mul, transpose_transpose, hS]
      · intro v
        have h1 := e.map_app v
        rw [QuadraticMap.weightedSumSquares_apply] at h1
        have h3 : S.toQuadraticForm' v = v ⬝ᵥ S *ᵥ v := toLinearMap₂'_apply' S v v
        have h4 : A *ᵥ v = e v := LinearMap.toMatrix'_mulVec _ v
        rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec v Aᵀ, vecMul_transpose,
          h4, ← h3, ← h1]
        simp [dotProduct]
    exact (sub_eq_zero.mp this).symm
  let σ : Fin (Module.finrank ℂ (Fin r → ℂ)) ≃ Fin r := finCongr (by simp)
  refine ⟨A.submatrix σ.symm id, ?_⟩
  rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id, hA]

lemma exists_sl {r : ℕ} (S : M r) (hS : Sᵀ = S) (hd : S.det = 1) :
    ∃ g : G r, (g : M r)ᵀ * (g : M r) = S := by
  obtain ⟨g, hg⟩ := exists_sqrt S hS hd
  have h2 : g.det * g.det = 1 := by rw [← hd, ← hg, det_mul, det_transpose]
  rcases mul_self_eq_one_iff.mp h2 with h | h
  · exact ⟨⟨g, h⟩, hg⟩
  · rcases isEmpty_or_nonempty (Fin r) with he | ⟨⟨i⟩⟩
    · exfalso
      rw [det_isEmpty] at h
      norm_num at h
    · let D : M r := diagonal (Function.update 1 i (-1))
      have hD : Dᵀ * D = 1 := by
        rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        ext j
        by_cases hj : j = i <;> simp [Function.update, hj]
      have hdet : D.det = -1 := by
        simp [D, det_diagonal, Finset.prod_update_of_mem]
      refine ⟨⟨D * g, by rw [det_mul, hdet, h]; norm_num⟩, ?_⟩
      show (D * g)ᵀ * (D * g) = S
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ, hD, Matrix.one_mul, hg]

def f (r : ℕ) (g : G r) : SymDetOne r :=
  ⟨(g : M r)ᵀ * (g : M r), by rw [transpose_mul, transpose_transpose], by
    rw [det_mul, det_transpose, g.det_coe, one_mul]⟩

instance act (r : ℕ) : MulAction (G r) (SymDetOne r) where
  smul g S := ⟨((g⁻¹ : G r) : M r)ᵀ * S.1 * ((g⁻¹ : G r) : M r), by
    rw [transpose_mul, transpose_mul, transpose_transpose, S.2.1, Matrix.mul_assoc], by
    rw [det_mul, det_mul, det_transpose, Matrix.SpecialLinearGroup.det_coe, S.2.2, one_mul, one_mul]⟩
  one_smul S := by
    apply Subtype.ext
    show ((1⁻¹ : G r) : M r)ᵀ * S.1 * ((1⁻¹ : G r) : M r) = S.1
    simp
  mul_smul g h S := by
    apply Subtype.ext
    show (((g * h)⁻¹ : G r) : M r)ᵀ * S.1 * (((g * h)⁻¹ : G r) : M r) =
      ((g⁻¹ : G r) : M r)ᵀ * (((h⁻¹ : G r) : M r)ᵀ * S.1 * ((h⁻¹ : G r) : M r)) *
        ((g⁻¹ : G r) : M r)
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, transpose_mul]
    simp only [Matrix.mul_assoc]

lemma smul_val {r : ℕ} (g : G r) (S : SymDetOne r) :
    ((g • S : SymDetOne r) : M r) = ((g⁻¹ : G r) : M r)ᵀ * S.1 * ((g⁻¹ : G r) : M r) := rfl

lemma smul_f {r : ℕ} (g h : G r) : g • f r h = f r (h * g⁻¹) := by
  apply Subtype.ext
  rw [smul_val]
  show _ = ((h * g⁻¹ : G r) : M r)ᵀ * ((h * g⁻¹ : G r) : M r)
  rw [Matrix.SpecialLinearGroup.coe_mul, transpose_mul]
  show _ * ((h : M r)ᵀ * (h : M r)) * _ = _
  simp only [Matrix.mul_assoc]

lemma f_surj (r : ℕ) : Function.Surjective (f r) := by
  rintro ⟨S, hS, hd⟩
  obtain ⟨g, hg⟩ := exists_sl S hS hd
  exact ⟨g, Subtype.ext hg⟩

instance (r : ℕ) : MulAction.IsPretransitive (G r) (SymDetOne r) where
  exists_smul_eq x y := by
    obtain ⟨h, rfl⟩ := f_surj r x
    obtain ⟨k, rfl⟩ := f_surj r y
    refine ⟨k⁻¹ * h, ?_⟩
    rw [smul_f]
    simp

lemma val_cont (r : ℕ) : Continuous (fun g : G r => (g : M r)) :=
  Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous

instance (r : ℕ) : ContinuousSMul (G r) (SymDetOne r) where
  continuous_smul := by
    have c : Continuous fun p : G r × SymDetOne r => ((p.1⁻¹ : G r) : M r) :=
      (val_cont r).comp (continuous_inv.comp continuous_fst)
    exact Continuous.subtype_mk
      ((c.matrix_transpose.matrix_mul (continuous_subtype_val.comp continuous_snd)).matrix_mul c) _

instance (r : ℕ) : SigmaCompactSpace (G r) := by
  have : SigmaCompactSpace (M r) := inferInstanceAs (SigmaCompactSpace (Fin r → Fin r → ℂ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.sigmaCompactSpace

instance (r : ℕ) : BaireSpace (SymDetOne r) := by
  have : LocallyCompactSpace (M r) := inferInstanceAs (LocallyCompactSpace (Fin r → Fin r → ℂ))
  have hc : IsClosed {S : M r | Sᵀ = S ∧ S.det = 1} :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).and
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have he : Topology.IsClosedEmbedding (Subtype.val : SymDetOne r → M r) :=
    hc.isClosedEmbedding_subtypeVal
  have : LocallyCompactSpace (SymDetOne r) := he.locallyCompactSpace
  infer_instance

lemma f_cont (r : ℕ) : Continuous (f r) :=
  Continuous.subtype_mk ((val_cont r).matrix_transpose.matrix_mul (val_cont r)) _

lemma f_open (r : ℕ) : IsOpenMap (f r) := by
  have h : f r = (fun g : G r => g • f r 1) ∘ (Homeomorph.inv (G r)) := by
    funext g
    simp [smul_f]
  rw [h]
  exact (isOpenMap_smul_of_sigmaCompact (f r 1)).comp (Homeomorph.inv (G r)).isOpenMap

lemma f_rel {r : ℕ} (a b : G r) :
    f r a = f r b ↔ MulAction.orbitRel (SO r) (G r) a b := by
  have hb : (b : M r) * ((b⁻¹ : G r) : M r) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  constructor
  · intro hab
    have hab' : (a : M r)ᵀ * (a : M r) = (b : M r)ᵀ * (b : M r) := congrArg Subtype.val hab
    refine ⟨⟨a * b⁻¹, ?_⟩, ?_⟩
    · show ((a * b⁻¹ : G r) : M r)ᵀ * ((a * b⁻¹ : G r) : M r) = 1
      rw [Matrix.SpecialLinearGroup.coe_mul, transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (a : M r)ᵀ, hab', Matrix.mul_assoc, hb, Matrix.mul_one,
        ← transpose_mul, hb, transpose_one]
    · show a * b⁻¹ * b = a
      simp
  · rintro ⟨⟨k, hk⟩, rfl⟩
    apply Subtype.ext
    show ((k * b : G r) : M r)ᵀ * ((k * b : G r) : M r) = (b : M r)ᵀ * (b : M r)
    have hk' : (k : M r)ᵀ * (k : M r) = 1 := hk
    rw [Matrix.SpecialLinearGroup.coe_mul, transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (k : M r)ᵀ, hk', Matrix.one_mul]

def L (r : ℕ) : Orbits r → SymDetOne r :=
  Quotient.lift (f r) (fun a b hab => (f_rel a b).mpr hab)

lemma L_bij (r : ℕ) : Function.Bijective (L r) := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with | _ a =>
    induction q using Quotient.inductionOn with | _ b =>
    intro h
    exact Quotient.sound ((f_rel a b).mp h)
  · intro y
    obtain ⟨g, rfl⟩ := f_surj r y
    exact ⟨Quotient.mk _ g, rfl⟩

lemma L_cont (r : ℕ) : Continuous (L r) := continuous_quot_lift _ (f_cont r)

lemma L_open (r : ℕ) : IsOpenMap (L r) := by
  intro U hU
  have : L r '' U = f r '' ((Quotient.mk _ : G r → Orbits r) ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      induction q using Quotient.inductionOn with | _ g =>
      exact ⟨g, hq, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨_, hg, rfl⟩
  rw [this]
  exact f_open r _ (hU.preimage continuous_quot_mk)

end OMA.Sol218919

theorem OMA.solution : type_of% @OMA.S_mo_218919.main := by
  intro r
  exact ⟨(Equiv.ofBijective _ (OMA.Sol218919.L_bij r)).toHomeomorphOfContinuousOpen
    (OMA.Sol218919.L_cont r) (OMA.Sol218919.L_open r), fun g => rfl⟩

