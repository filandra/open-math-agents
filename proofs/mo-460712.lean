import OMAStatements.S_mo_460712

theorem OMA.solution : type_of% @OMA.S_mo_460712.main := by
  intro G _ _ p hp
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  refine ⟨(P : Subgroup G), P.isPGroup', P.not_dvd_index⟩
