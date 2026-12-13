import OMAStatements.S_mo_458321

theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x a b h k
  constructor <;> intro <;> refine ⟨by linarith, by linarith, by ring⟩
