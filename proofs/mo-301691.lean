import OMAStatements.S_mo_301691

open OMA.S_mo_301691

theorem iterate_backward (R : Type) [Zero R] (n : ℕ) (y : ℕ → R) (k : ℕ) :
    (backward^[n] y) k = y (k + n) := by
  induction n generalizing y k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, Function.comp_apply, ih, backward,
      show k + n + 1 = k + (n + 1) from by omega]

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  intro R _ s
  constructor
  · intro x
    funext k
    simp [backward, forward]
  · refine ⟨s.sup id + 1, by omega, fun n hn x => ?_⟩
    funext k
    rw [iterate_backward]
    simp only [projection]
    have hmem : k + n ∉ s := by
      intro h
      have hle : k + n ≤ s.sup id := Finset.le_sup (f := id) h
      omega
    simp [hmem]
