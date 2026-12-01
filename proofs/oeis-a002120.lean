import OMAStatements.S_oeis_a002120

open OMA.S_oeis_a002120

/-- Recurrence functional. -/
def F : (n : ℕ) → ((m : ℕ) → m < n → ℤ) → ℤ := fun n ih =>
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => -2
  | m + 3 =>
      (if Nat.Prime (m + 3) then (-1 : ℤ) ^ (m + 3 + 1) * ((m + 3 : ℕ) : ℤ) else 0) -
        ih (m + 1) (by omega) +
        ∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          (if h : m + 3 - q < m + 3 then ih (m + 3 - q) h else 0)

/-- The sequence defined by the recurrence. -/
noncomputable def a (n : ℕ) : ℤ := Nat.strongRecOn n F

theorem a_eq (n : ℕ) : a n = F n (fun m _ => a m) := by
  show Nat.strongRecOn n F = F n (fun m _ => a m)
  rw [Nat.strongRecOn_eq]
  rfl

theorem a0 : a 0 = 0 := a_eq 0
theorem a1 : a 1 = 0 := a_eq 1
theorem a2 : a 2 = -2 := a_eq 2

/-- Unfolding at `m + 3`, with plain (unguarded) recursive calls. -/
theorem a_succ (m : ℕ) :
    a (m + 3) =
      (if Nat.Prime (m + 3) then (-1 : ℤ) ^ (m + 3 + 1) * ((m + 3 : ℕ) : ℤ) else 0) -
        a (m + 1) +
        ∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (m + 3 - q) := by
  have hsum : (∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
        (if h : m + 3 - q < m + 3 then a (m + 3 - q) else 0))
      = ∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (m + 3 - q) := by
    apply Finset.sum_congr rfl
    intro q hq
    have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
    have hqr : q < m + 3 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
    have hlt : m + 3 - q < m + 3 := by omega
    rw [dif_pos hlt]
  rw [a_eq]
  simp only [F]
  rw [hsum]

theorem spec : IsA002120 a := by
  refine ⟨a0, a1, a2, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [a_succ]
  have h2 : (m + 3 : ℕ) - 2 = m + 1 := by omega
  rw [h2]
  ring

theorem eq_of_spec {b : ℕ → ℤ} (hb : IsA002120 b) (n : ℕ) : b n = a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | m
    · rw [a0]; exact hb.1
    · rw [a1]; exact hb.2.1
    · rw [a2]; exact hb.2.2.1
    · have hrec := hb.2.2.2 (m + 3) (by omega)
      have h2 : (m + 3 : ℕ) - 2 = m + 1 := by omega
      rw [h2] at hrec
      rw [a_succ]
      rw [ih (m + 1) (by omega)] at hrec
      have hsum : (∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (m + 3 - q))
          = ∑ q ∈ (Finset.range (m + 3)).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (m + 3 - q) := by
        apply Finset.sum_congr rfl
        intro q hq
        have hq3 : 3 ≤ q := (Finset.mem_filter.mp hq).2.2
        have hqr : q < m + 3 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        have hlt : m + 3 - q < m + 3 := by omega
        rw [ih (m + 3 - q) hlt]
      rw [hsum] at hrec
      linarith [hrec]

theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨a, spec, ?_⟩
  intro b hb
  funext n
  exact eq_of_spec hb n
