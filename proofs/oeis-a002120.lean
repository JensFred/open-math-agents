import OMAStatements.S_oeis_a002120
import Mathlib

namespace OMA.A002120Recurrence

open OMA.S_oeis_a002120

private def eligible (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun q => q.Prime ∧ 3 ≤ q

private def primeOutput (n : ℕ) : ℤ := if n.Prime then (-1 : ℤ) ^ (n + 1) * n else 0

private theorem previous_lt {n q : ℕ} (hq : q ∈ eligible n) : n - q < n := by
  obtain ⟨hr, _, hq⟩ := Finset.mem_filter.mp hq
  have hqn := Finset.mem_range.mp hr
  omega

private noncomputable def value (n : ℕ) : ℤ :=
  WellFounded.fix Nat.lt_wfRel.wf
    (fun m (earlier : ∀ i, i < m → ℤ) =>
      if hm : 2 < m then
        primeOutput m - earlier (m - 2) (by omega) +
          ∑ q ∈ (eligible m).attach, earlier (m - q.val) (previous_lt q.property)
      else if m = 2 then -2 else 0) n

private theorem value_small (n : ℕ) (h : n ≤ 2) :
    value n = if n = 2 then -2 else 0 := by
  rw [value, WellFounded.fix_eq, dif_neg (not_lt.mpr h)]

private theorem value_step (n : ℕ) (hn : 2 < n) :
    value n = primeOutput n - value (n - 2) + ∑ q ∈ eligible n, value (n - q) := by
  conv_lhs => rw [value, WellFounded.fix_eq, dif_pos hn]
  change primeOutput n - value (n - 2) + (∑ q ∈ (eligible n).attach, value (n - q.val)) =
    primeOutput n - value (n - 2) + ∑ q ∈ eligible n, value (n - q)
  rw [Finset.sum_attach (s := eligible n) (f := fun q => value (n - q))]

end OMA.A002120Recurrence

open OMA.S_oeis_a002120 OMA.A002120Recurrence in
theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨value, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using value_small 0 (by decide)
  · simpa using value_small 1 (by decide)
  · simpa using value_small 2 (by decide)
  · intro n hn
    change value n + value (n - 2) - (∑ q ∈ eligible n, value (n - q)) = primeOutput n
    rw [value_step n hn]
    ring
  · intro a ha
    obtain ⟨h0, h1, h2, hstep⟩ := ha
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : 2 < n
      · have hs :
            (∑ q ∈ eligible n, a (n - q)) = ∑ q ∈ eligible n, value (n - q) :=
          Finset.sum_congr rfl (fun _ hq => ih _ (previous_lt hq))
        have h := hstep n hn
        change a n + a (n - 2) - (∑ q ∈ eligible n, a (n - q)) = primeOutput n at h
        rw [ih (n - 2) (by omega), hs] at h
        rw [value_step n hn]
        linarith
      · have hle : n ≤ 2 := by omega
        rw [value_small n hle]
        interval_cases n
        · simpa using h0
        · simpa using h1
        · simpa using h2
