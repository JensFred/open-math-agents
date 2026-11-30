import OMAStatements.S_oeis_a002123
import Mathlib

namespace OMA.A002123Recurrence

open OMA.S_oeis_a002123

private def eligible (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun q => q.Prime ∧ 3 ≤ q

private def primeOutput (n : ℕ) : ℤ := ((if n.Prime then n else 0 : ℕ) : ℤ)

private theorem previous_lt {n q : ℕ} (hq : q ∈ eligible n) : n - q < n := by
  obtain ⟨hr, _, hq⟩ := Finset.mem_filter.mp hq
  have hqn := Finset.mem_range.mp hr
  omega

private noncomputable def value (n : ℕ) : ℤ :=
  WellFounded.fix Nat.lt_wfRel.wf
    (fun m (earlier : ∀ i, i < m → ℤ) =>
      if 2 < m then
        primeOutput m - ∑ q ∈ (eligible m).attach, earlier (m - q.val) (previous_lt q.property)
      else 0) n

private theorem value_small (n : ℕ) (h : n ≤ 2) : value n = 0 := by
  rw [value, WellFounded.fix_eq, if_neg (not_lt.mpr h)]

private theorem value_step (n : ℕ) (hn : 2 < n) :
    value n = primeOutput n - ∑ q ∈ eligible n, value (n - q) := by
  conv_lhs => rw [value, WellFounded.fix_eq, if_pos hn]
  change primeOutput n - (∑ q ∈ (eligible n).attach, value (n - q.val)) =
    primeOutput n - ∑ q ∈ eligible n, value (n - q)
  rw [Finset.sum_attach (s := eligible n) (f := fun q => value (n - q))]

end OMA.A002123Recurrence

open OMA.S_oeis_a002123 OMA.A002123Recurrence in
theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  refine ⟨value, ⟨value_small 0 (by decide), value_small 1 (by decide),
    value_small 2 (by decide), ?_⟩, ?_⟩
  · intro n hn
    change value n + (∑ q ∈ eligible n, value (n - q)) = primeOutput n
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
        change a n + (∑ q ∈ eligible n, a (n - q)) = primeOutput n at h
        rw [hs] at h
        rw [value_step n hn]
        linarith
      · have hle : n ≤ 2 := by omega
        rw [value_small n hle]
        interval_cases n
        · exact h0
        · exact h1
        · exact h2
