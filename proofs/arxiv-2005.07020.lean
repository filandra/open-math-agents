import OMAStatements.S_arxiv_2005_07020

open OMA.S_arxiv_2005_07020

set_option maxHeartbeats 4000000 in

private lemma row0 (a b r : ℤ) : runners a b r 0 = ![0, a, b, r, 2 * r - b, 2 * r - a, 2 * r] := by
  funext j
  fin_cases j <;> simp [runners, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private lemma row1 (a b r : ℤ) : runners a b r 1 = ![0, 2 * r + 1, a, b, r, 2 * r - b, 2 * r - a] := by
  funext j
  fin_cases j <;> simp [runners, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private lemma row2 (a b r : ℤ) : runners a b r 2 = ![0, a, 2 * r + 1 - a, 2 * r + 1, b, r, 2 * r - b] := by
  funext j
  fin_cases j <;> simp [runners, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private lemma row3 (a b r : ℤ) : runners a b r 3 = ![0, a, b, 2 * r + 1 - b, 2 * r + 1 - a, 2 * r + 1, r] := by
  funext j
  fin_cases j <;> simp [runners, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private lemma row4 (a b r : ℤ) : runners a b r 4 = ![0, r + 1, 2 * r + 2, a, b, 2 * r + 1 - b, 2 * r + 1 - a] := by
  funext j
  fin_cases j <;> simp [runners, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private lemma row5 (a b r : ℤ) : runners a b r 5 = ![0, a, r + 1, 2 * r + 2 - a, 2 * r + 2, b, 2 * r + 1 - b] := by
  funext j
  fin_cases j <;> simp [runners, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons] <;> ring

private lemma sq0 (a b r : ℤ) :
    squares a b r 0 = (7 * r + 3) ^ 2 + (7 * r + 2 - 7 * a) ^ 2 + (7 * r + 1 - 7 * b) ^ 2 := rfl
private lemma sq1 (a b r : ℤ) :
    squares a b r 1 = (7 * r + 4) ^ 2 + (7 * r + 2 - 7 * a) ^ 2 + (7 * r + 1 - 7 * b) ^ 2 := rfl
private lemma sq2 (a b r : ℤ) :
    squares a b r 2 = (7 * r + 5) ^ 2 + (7 * r + 4 - 7 * a) ^ 2 + (7 * r + 1 - 7 * b) ^ 2 := rfl
private lemma sq3 (a b r : ℤ) :
    squares a b r 3 = (7 * r + 6) ^ 2 + (7 * r + 5 - 7 * a) ^ 2 + (7 * r + 4 - 7 * b) ^ 2 := rfl
private lemma sq4 (a b r : ℤ) :
    squares a b r 4 = (7 * r + 8) ^ 2 + (7 * r + 5 - 7 * a) ^ 2 + (7 * r + 4 - 7 * b) ^ 2 := rfl
private lemma sq5 (a b r : ℤ) :
    squares a b r 5 = (7 * r + 9) ^ 2 + (7 * r + 8 - 7 * a) ^ 2 + (7 * r + 4 - 7 * b) ^ 2 := rfl

private theorem key0 : ∀ (a b r : ℤ),
    7 * twiceSize (runners a b r 0) + 28 = 2 * squares a b r 0 := by
  intro a b r
  rw [row0, sq0]
  simp only [twiceSize, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  ring

private theorem key1 : ∀ (a b r : ℤ),
    7 * twiceSize (runners a b r 1) + 28 = 2 * squares a b r 1 := by
  intro a b r
  rw [row1, sq1]
  simp only [twiceSize, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  ring

private theorem key2 : ∀ (a b r : ℤ),
    7 * twiceSize (runners a b r 2) + 28 = 2 * squares a b r 2 := by
  intro a b r
  rw [row2, sq2]
  simp only [twiceSize, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  ring

private theorem key3 : ∀ (a b r : ℤ),
    7 * twiceSize (runners a b r 3) + 28 = 2 * squares a b r 3 := by
  intro a b r
  rw [row3, sq3]
  simp only [twiceSize, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  ring

private theorem key4 : ∀ (a b r : ℤ),
    7 * twiceSize (runners a b r 4) + 28 = 2 * squares a b r 4 := by
  intro a b r
  rw [row4, sq4]
  simp only [twiceSize, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  ring

private theorem key5 : ∀ (a b r : ℤ),
    7 * twiceSize (runners a b r 5) + 28 = 2 * squares a b r 5 := by
  intro a b r
  rw [row5, sq5]
  simp only [twiceSize, Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_07020.main := by
  intro n a b r k _
  fin_cases k
  · have key := key0 (a : ℤ) (b : ℤ) (r : ℤ)
    show (twiceSize (runners (a : ℤ) (b : ℤ) (r : ℤ) 0) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares (a : ℤ) (b : ℤ) (r : ℤ) 0)
    constructor <;> intro h <;> omega
  · have key := key1 (a : ℤ) (b : ℤ) (r : ℤ)
    show (twiceSize (runners (a : ℤ) (b : ℤ) (r : ℤ) 1) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares (a : ℤ) (b : ℤ) (r : ℤ) 1)
    constructor <;> intro h <;> omega
  · have key := key2 (a : ℤ) (b : ℤ) (r : ℤ)
    show (twiceSize (runners (a : ℤ) (b : ℤ) (r : ℤ) 2) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares (a : ℤ) (b : ℤ) (r : ℤ) 2)
    constructor <;> intro h <;> omega
  · have key := key3 (a : ℤ) (b : ℤ) (r : ℤ)
    show (twiceSize (runners (a : ℤ) (b : ℤ) (r : ℤ) 3) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares (a : ℤ) (b : ℤ) (r : ℤ) 3)
    constructor <;> intro h <;> omega
  · have key := key4 (a : ℤ) (b : ℤ) (r : ℤ)
    show (twiceSize (runners (a : ℤ) (b : ℤ) (r : ℤ) 4) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares (a : ℤ) (b : ℤ) (r : ℤ) 4)
    constructor <;> intro h <;> omega
  · have key := key5 (a : ℤ) (b : ℤ) (r : ℤ)
    show (twiceSize (runners (a : ℤ) (b : ℤ) (r : ℤ) 5) = 2 * (n : ℤ) ↔
      7 * (n : ℤ) + 14 = squares (a : ℤ) (b : ℤ) (r : ℤ) 5)
    constructor <;> intro h <;> omega
