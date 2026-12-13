import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hf
  obtain ⟨a, ha⟩ := hf (.swap 0 1)
  obtain ⟨b, hb⟩ := hf (.swap 1 2)
  have := congrArg f (mul_comm a b)
  simp [ha, hb] at this
  revert this
  decide
