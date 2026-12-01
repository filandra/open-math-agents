import OMAStatements.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (fun z => z ≤ x), fun x y => ?_⟩
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (fun z => z ≤ x) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, le_refl x⟩
    exact (Finset.mem_filter.mp (h hx)).2
  · intro h z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨Finset.mem_univ z, le_trans hz.2 h⟩
