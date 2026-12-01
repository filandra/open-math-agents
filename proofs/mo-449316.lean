import OMAStatements.S_mo_449316

theorem OMA.solution : type_of% @OMA.S_mo_449316.main := by
  intro G _ H f
  constructor
  · intro hf
    refine ⟨fun g => f g * g⁻¹, ?_, fun g => ?_⟩
    · intro g h hh
      show f (g * h) * (g * h)⁻¹ = f g * g⁻¹
      rw [hf g h hh]
      group
    · show f g = f g * g⁻¹ * g
      group
  · rintro ⟨F, hF, hf⟩
    intro g h hh
    rw [hf (g * h), hF g h hh, hf g]
    group
