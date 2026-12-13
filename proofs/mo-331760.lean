import OMAStatements.S_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨(2 * ·), fun x => if 1/2 < x then 2 * x else 2 * x - 1, ?_, ?_, ?_,
    Set.Ioo_infinite (by norm_num), ?_⟩
  · rintro x ⟨h, -⟩
    exact ⟨by positivity, by ring⟩
  · rintro x ⟨h, -⟩
    simp only [if_pos h]
    exact ⟨by positivity, by ring, by nlinarith, trivial⟩
  · rintro x ⟨-, h⟩
    simp only [if_neg h.not_gt]
    exact ⟨by linarith, by ring, by nlinarith, by linarith⟩
  · rintro x ⟨h, -⟩ y ⟨k, -⟩ e
    simp only at e
    nlinarith
