import OMAStatements.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b, a ≠ b → G.Adj a b
  · exact Or.inl h
  · push Not at h
    obtain ⟨a, b, hab, hnab⟩ := h
    have hc : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> decide
    obtain ⟨c, hca, hcb⟩ := hc
    exact Or.inr ⟨a, b, c, hab, hca.symm, hcb.symm, fun hh => hnab hh.1⟩
