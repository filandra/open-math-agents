import OMAStatements.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have key : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, (V*X*W)*(V*Y*W) = V*(X*Y)*W := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W V (Y*W), hWV, Matrix.one_mul, ← Matrix.mul_assoc X Y W]
  have conj : ∀ X : Matrix (Fin n) (Fin n) ℂ, W*(V*X*W)*V = X := by
    intro X
    simp only [Matrix.mul_assoc]
    rw [hWV, Matrix.mul_one, ← Matrix.mul_assoc W V X, hWV, Matrix.one_mul]
  constructor
  · intro h
    have h2 : V*(A*B)*W = V*(B*A)*W := by rw [← key A B, ← key B A]; exact h
    have h3 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => W*M*V) h2
    rw [conj (A*B), conj (B*A)] at h3
    exact h3
  · intro h
    rw [key A B, key B A, h]
