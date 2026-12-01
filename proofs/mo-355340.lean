import OMAStatements.S_mo_355340

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_355340.main := by
  intro n A
  have h0 : ¬ Module.End.HasEigenvalue (Matrix.toLin' A) 0 ↔
      ∀ m : Fin n → ℝ, (Matrix.toLin' A) m = 0 → m = 0 :=
    (LinearMap.not_hasEigenvalue_zero_tfae _).out 0 5
  rw [h0]
  constructor
  · intro h
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have hsub : (Matrix.toLin' A) (v - w) = 0 := by
      rw [Matrix.toLin'_apply, Matrix.mulVec_sub, hvw, sub_self]
    exact sub_eq_zero.mp (h _ hsub)
  · intro h m hm
    have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr h
    have h0v : A *ᵥ m = 0 := by rw [← Matrix.toLin'_apply]; exact hm
    have : A *ᵥ m = A *ᵥ 0 := by rw [h0v, Matrix.mulVec_zero]
    exact hinj this
