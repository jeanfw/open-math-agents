import OMAStatements.S_mo_327128

namespace OMA.W_mo_327128

abbrev V := Fin 2 → ℂ

noncomputable def ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

theorem ω_apply (x y : V) : ω x y = x 0 * y 1 - x 1 * y 0 := rfl

def L : Submodule ℂ V := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)

theorem mem_L (v : V) : v ∈ L ↔ v 1 = 0 := by simp [L]

def F (i : ℤ) : Submodule ℂ V := if i ≤ -1 then ⊤ else if i = 0 then L else ⊥

theorem F_neg : F (-1) = ⊤ := by simp [F]
theorem F_zero : F 0 = L := by simp [F]
theorem F_one : F 1 = ⊥ := by simp [F]

end OMA.W_mo_327128

open OMA.W_mo_327128 in
theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have hb := h V ω 1 0 0 1 F
    (by intro x y; simp only [ω_apply]; ring)
    (by
      intro x hx
      have h1 := hx ![0, 1]
      have h2 := hx ![1, 0]
      simp [ω_apply] at h1 h2
      ext i; fin_cases i <;> simp [h1, h2])
    (by intro g x y; rfl)
    (by intro v l; exact ⟨MvPolynomial.C (l v), by simp⟩)
    (by intro v l; simp [hasDerivAt_const])
    (by simpa using F_neg) (by simpa using F_one)
    (by
      intro i h1 h2
      have : i = -1 ∨ i = 0 := by omega
      rcases this with rfl | rfl
      · simp [F_neg, F_zero]
      · simp [F_zero, F_one])
    (by
      intro i h1 h2 v
      have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [neg_neg, F_one, F_neg, Submodule.mem_bot, Submodule.mem_top, true_imp_iff]
        constructor
        · rintro rfl w; simp
        · intro hv
          have h1 := hv ![0, 1]
          have h2 := hv ![1, 0]
          simp [ω_apply] at h1 h2
          ext i; fin_cases i <;> simp [h1, h2]
      · simp only [neg_zero, F_zero, mem_L, ω_apply]
        constructor
        · intro hv w hw; simp [hv, hw]
        · intro hv
          have h1 := hv ![1, 0] (by simp)
          simpa using h1
      · simp [F_one, F_neg])
    (by intro i _ _ v hv; simp)
    (by intro i _ _ v hv; simp)
    (-1) (by norm_num) (by norm_num)
  have hL : (![1, 0] : V) ∈ F (-1) ⊓ (F (-(-1) - 1)).map
      ((1 : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (V ≃ₗ[ℂ] V)) OMA.S_mo_327128.reflection).toLinearMap := by
    refine ⟨by simp [F_neg], ⟨![1, 0], ?_, rfl⟩⟩
    norm_num [F_zero, mem_L]
  have key := @hb.1 ⟨![1, 0], hL⟩ ⟨0, zero_mem _⟩ (by
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    simp [F_zero, mem_L])
  have := congrFun (congrArg Subtype.val key) 0
  simp at this

