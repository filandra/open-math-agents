import OMAStatements.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  refine ⟨fun x => x, fun x => by fin_cases x <;> decide, by decide⟩
