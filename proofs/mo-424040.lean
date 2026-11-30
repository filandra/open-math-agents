import OMAStatements.S_mo_424040

set_option maxRecDepth 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_424040.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  have h : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
