
import Mathlib.Tactic

namespace NaturalMath.PairSyncDef

-- ============================================================================
-- 1. Abstract algebraic model of odd-space pairs and derivation of PairSync (ΔP = ΔC)
-- ============================================================================

/-- Three components of odd-space pairs (prime pairs Pp, composite pairs Cc, mixed pairs Mm).
    Uses ℚ so that the diagonal odd pair (n, n) can be represented with weight 0.5. -/
structure PairState where
  Pp : ℚ
  Cc : ℚ
  Mm : ℚ
  deriving Repr, DecidableEq

/-- Baseline averages (Pp_avg, Cc_avg, Mm_avg) -/
structure AvgState where
  Pp_avg : ℚ
  Cc_avg : ℚ
  Mm_avg : ℚ
  deriving Repr, DecidableEq

/-- Deviations ΔP, ΔC, ΔM -/
def dPp (s : PairState) (a : AvgState) : ℚ := s.Pp - a.Pp_avg
def dCc (s : PairState) (a : AvgState) : ℚ := s.Cc - a.Cc_avg
def dMm (s : PairState) (a : AvgState) : ℚ := s.Mm - a.Mm_avg

/-- Pair synchronization: state where the deviations of same-type pairs coincide (ΔP = ΔC) -/
def PairSync (s : PairState) (a : AvgState) : Prop :=
  dPp s a = dCc s a

/-- Baseline averages determined by the fundamental theorem of symmetric polynomials
    from the prime count a and composite count b -/
def avgStateOfCounts (a b : ℚ) : AvgState where
  Pp_avg := a ^ 2 / (2 * (a + b))
  Cc_avg := b ^ 2 / (2 * (a + b))
  Mm_avg := a * b / (a + b)

/-- Marginal sum constraints satisfied by the three-component decomposition of the odd space -/
def MarginalValid (s : PairState) (a b : ℚ) : Prop :=
  2 * s.Pp + s.Mm = a ∧ 2 * s.Cc + s.Mm = b

/-- The sum of the baseline averages equals Tp = (a + b) / 2 -/
theorem avg_total_eq (a b : ℚ) (hab : a + b ≠ 0) :
    (avgStateOfCounts a b).Pp_avg + (avgStateOfCounts a b).Cc_avg +
      (avgStateOfCounts a b).Mm_avg = (a + b) / 2 := by
  unfold avgStateOfCounts
  field_simp
  ring

/-- Under the marginal sum constraints, the actual pair sum also equals (a + b) / 2 -/
theorem state_total_eq {s : PairState} {a b : ℚ} (hm : MarginalValid s a b) :
    s.Pp + s.Cc + s.Mm = (a + b) / 2 := by
  rcases hm with ⟨ha, hb⟩
  linarith

/-- When the sum of the three components equals the sum of the baseline averages,
    the sum of the deviations is 0 (ΔP + ΔC + ΔM = 0) -/
theorem delta_sum_zero (s : PairState) (a : AvgState)
    (h_total : s.Pp + s.Cc + s.Mm = a.Pp_avg + a.Cc_avg + a.Mm_avg) :
    dPp s a + dCc s a + dMm s a = 0 := by
  unfold dPp dCc dMm
  linarith

/-- Under pair synchronization and equal totals, ΔM = -2 * ΔP -/
theorem sync_dMm_eq_neg_two_dPp (s : PairState) (a : AvgState)
    (h_total : s.Pp + s.Cc + s.Mm = a.Pp_avg + a.Cc_avg + a.Mm_avg)
    (h_sync : PairSync s a) :
    dMm s a = -2 * dPp s a := by
  have h0 := delta_sum_zero s a h_total
  unfold PairSync at h_sync
  linarith

/-- PairSync (ΔP = ΔC) is derived as a theorem solely from the marginal sum constraints and a + b ≠ 0 -/
theorem pair_sync_of_marginal {s : PairState} {a b : ℚ}
    (hab : a + b ≠ 0) (hm : MarginalValid s a b) :
    PairSync s (avgStateOfCounts a b) := by
  rcases hm with ⟨ha, hb⟩
  unfold PairSync dPp dCc avgStateOfCounts
  have h_diff_s : s.Pp - s.Cc = (a - b) / 2 := by linarith
  have h_diff_avg : a ^ 2 / (2 * (a + b)) - b ^ 2 / (2 * (a + b)) = (a - b) / 2 := by
    field_simp
    ring
  linarith

/-- ΔP + ΔC + ΔM = 0 follows from the marginal sum constraints -/
theorem delta_sum_zero_of_marginal {s : PairState} {a b : ℚ}
    (hab : a + b ≠ 0) (hm : MarginalValid s a b) :
    dPp s (avgStateOfCounts a b) + dCc s (avgStateOfCounts a b) +
      dMm s (avgStateOfCounts a b) = 0 := by
  apply delta_sum_zero
  rw [state_total_eq hm, avg_total_eq a b hab]

/-- ΔM = -2 * ΔP follows from the marginal sum constraints -/
theorem sync_dMm_eq_neg_two_dPp_of_marginal {s : PairState} {a b : ℚ}
    (hab : a + b ≠ 0) (hm : MarginalValid s a b) :
    dMm s (avgStateOfCounts a b) = -2 * dPp s (avgStateOfCounts a b) := by
  exact sync_dMm_eq_neg_two_dPp s (avgStateOfCounts a b)
    (by rw [state_total_eq hm, avg_total_eq a b hab])
    (pair_sync_of_marginal hab hm)

-- ============================================================================
-- 2. Instantiation to the concrete odd space 3 ≤ k ≤ 2n - 3 (assumption-free proof of PairSync)
-- ============================================================================

/-- Odd space (all odd integers k with 3 ≤ k ≤ 2n - 3) -/
def oddSpace (n : ℕ) : Finset ℕ :=
  (Finset.Icc 3 (2 * n - 3)).filter (fun k => k % 2 = 1)

/-- Sets of primes and composites within the odd space -/
def primeSet (n : ℕ) : Finset ℕ := (oddSpace n).filter Nat.Prime
def compSet (n : ℕ) : Finset ℕ := (oddSpace n).filter (fun k => ¬ Nat.Prime k)

/-- Prime count a(2n) and composite count b(2n) -/
def primeCount (n : ℕ) : ℚ := ((primeSet n).card : ℚ)
def compCount (n : ℕ) : ℚ := ((compSet n).card : ℚ)

/-- Classification of ordered odd pairs satisfying x + y = 2n -/
def ppOrd (n : ℕ) : Finset ℕ := (primeSet n).filter (fun k => Nat.Prime (2 * n - k))
def ccOrd (n : ℕ) : Finset ℕ := (compSet n).filter (fun k => ¬ Nat.Prime (2 * n - k))
def pcOrd (n : ℕ) : Finset ℕ := (primeSet n).filter (fun k => ¬ Nat.Prime (2 * n - k))
def cpOrd (n : ℕ) : Finset ℕ := (compSet n).filter (fun k => Nat.Prime (2 * n - k))

/-- Pair state (Pp, Cc, Mm) and baseline average state in the concrete odd space -/
def goldbachPairState (n : ℕ) : PairState where
  Pp := ((ppOrd n).card : ℚ) / 2
  Cc := ((ccOrd n).card : ℚ) / 2
  Mm := ((pcOrd n).card : ℚ)

def goldbachAvgState (n : ℕ) : AvgState :=
  avgStateOfCounts (primeCount n) (compCount n)

theorem primeCount_add_compCount_eq_oddSpace_card (n : ℕ) :
    (primeSet n).card + (compSet n).card = (oddSpace n).card := by
  unfold primeSet compSet
  exact Finset.card_filter_add_card_filter_not Nat.Prime

theorem oddSpace_card_pos (n : ℕ) (hn : 3 ≤ n) : 0 < (oddSpace n).card := by
  apply Finset.card_pos.mpr
  refine ⟨3, ?_⟩
  simp only [oddSpace, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨le_rfl, by omega⟩, by decide⟩

theorem primeCount_add_compCount_ne_zero (n : ℕ) (hn : 3 ≤ n) :
    primeCount n + compCount n ≠ 0 := by
  unfold primeCount compCount
  have hcard : (primeSet n).card + (compSet n).card = (oddSpace n).card :=
    primeCount_add_compCount_eq_oddSpace_card n
  have hpos : 0 < (oddSpace n).card := oddSpace_card_pos n hn
  have hsum_pos : 0 < (primeSet n).card + (compSet n).card := hcard.symm ▸ hpos
  have hq : (0 : ℚ) < ((primeSet n).card : ℚ) + ((compSet n).card : ℚ) := by
    exact_mod_cast hsum_pos
  exact ne_of_gt hq

theorem ppOrd_card_add_pcOrd_card (n : ℕ) :
    (ppOrd n).card + (pcOrd n).card = (primeSet n).card := by
  unfold ppOrd pcOrd
  exact Finset.card_filter_add_card_filter_not (fun k => Nat.Prime (2 * n - k))

theorem ccOrd_card_add_cpOrd_card (n : ℕ) :
    (ccOrd n).card + (cpOrd n).card = (compSet n).card := by
  unfold ccOrd cpOrd
  have h := Finset.card_filter_add_card_filter_not (s := compSet n) (fun k => Nat.Prime (2 * n - k))
  linarith

/-- By the involution k ↦ 2n - k, the counts of (prime, composite) and (composite, prime) pairs are equal -/
theorem pcOrd_card_eq_cpOrd_card (n : ℕ) (hn : 3 ≤ n) :
    (pcOrd n).card = (cpOrd n).card := by
  refine Finset.card_nbij (fun k => 2 * n - k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, pcOrd, primeSet, cpOrd, compSet, Finset.mem_filter,
      oddSpace, Finset.mem_Icc, and_assoc] at hk ⊢
    rcases hk with ⟨hk3, hkn, hkodd, hkp, hknc⟩
    refine ⟨by omega, by omega, by omega, hknc, ?_⟩
    have h_inv : 2 * n - (2 * n - k) = k := by omega
    rw [h_inv]
    exact hkp
  · intro k₁ hk₁ k₂ hk₂ h_eq
    simp only [Finset.mem_coe, pcOrd, primeSet, Finset.mem_filter, oddSpace,
      Finset.mem_Icc, and_assoc] at hk₁ hk₂
    dsimp only at h_eq
    omega
  · intro y hy
    simp only [Finset.mem_coe, cpOrd, compSet, Finset.mem_filter, oddSpace,
      Finset.mem_Icc, and_assoc] at hy
    rcases hy with ⟨hy3, hyn, hyodd, hync, hyp⟩
    refine ⟨2 * n - y, ?_, ?_⟩
    · simp only [Finset.mem_coe, pcOrd, primeSet, Finset.mem_filter, oddSpace,
        Finset.mem_Icc, and_assoc]
      refine ⟨by omega, by omega, by omega, hyp, ?_⟩
      have h_inv : 2 * n - (2 * n - y) = y := by omega
      rw [h_inv]
      exact hync
    · dsimp only
      omega

/-- Proof that the concrete odd space always satisfies the marginal sum constraints -/
theorem goldbach_marginal_valid (n : ℕ) (hn : 3 ≤ n) :
    MarginalValid (goldbachPairState n) (primeCount n) (compCount n) := by
  unfold MarginalValid goldbachPairState primeCount compCount
  have h1 : (ppOrd n).card + (pcOrd n).card = (primeSet n).card :=
    ppOrd_card_add_pcOrd_card n
  have h2 : (ccOrd n).card + (cpOrd n).card = (compSet n).card :=
    ccOrd_card_add_cpOrd_card n
  have h3 : (pcOrd n).card = (cpOrd n).card :=
    pcOrd_card_eq_cpOrd_card n hn
  constructor
  · have hq : ((ppOrd n).card : ℚ) + ((pcOrd n).card : ℚ) = ((primeSet n).card : ℚ) := by
      exact_mod_cast h1
    linarith
  · have hq : ((ccOrd n).card : ℚ) + ((pcOrd n).card : ℚ) = ((compSet n).card : ℚ) := by
      rw [h3]
      exact_mod_cast h2
    linarith

/-- [Zero assumptions] Pair synchronization (ΔP = ΔC) holds for all n ≥ 3 (2n ≥ 6) -/
theorem goldbach_pair_sync (n : ℕ) (hn : 3 ≤ n) :
    PairSync (goldbachPairState n) (goldbachAvgState n) := by
  unfold goldbachAvgState
  exact pair_sync_of_marginal
    (primeCount_add_compCount_ne_zero n hn)
    (goldbach_marginal_valid n hn)

/-- [Zero assumptions] ΔP + ΔC + ΔM = 0 holds for all n ≥ 3 -/
theorem goldbach_delta_sum_zero (n : ℕ) (hn : 3 ≤ n) :
    dPp (goldbachPairState n) (goldbachAvgState n) +
    dCc (goldbachPairState n) (goldbachAvgState n) +
    dMm (goldbachPairState n) (goldbachAvgState n) = 0 := by
  unfold goldbachAvgState
  exact delta_sum_zero_of_marginal
    (primeCount_add_compCount_ne_zero n hn)
    (goldbach_marginal_valid n hn)

/-- [Zero assumptions] ΔM = -2 * ΔP holds for all n ≥ 3 -/
theorem goldbach_sync_dMm_eq_neg_two_dPp (n : ℕ) (hn : 3 ≤ n) :
    dMm (goldbachPairState n) (goldbachAvgState n) =
      -2 * dPp (goldbachPairState n) (goldbachAvgState n) := by
  unfold goldbachAvgState
  exact sync_dMm_eq_neg_two_dPp_of_marginal
    (primeCount_add_compCount_ne_zero n hn)
    (goldbach_marginal_valid n hn)

/-- The cardinality of the odd space is n - 2 (for 3 ≤ n) -/
theorem oddSpace_card_eq (n : ℕ) (hn : 3 ≤ n) :
    (oddSpace n).card = n - 2 := by
  have hico : (Finset.Ico 0 (n - 2)).card = n - 2 := by simp
  rw [← hico]
  symm
  refine Finset.card_nbij (fun j => 2 * j + 3) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_Ico] at hj
    simp only [Finset.mem_coe, oddSpace, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    omega
  · intro k hk
    simp only [Finset.mem_coe, oddSpace, Finset.mem_filter, Finset.mem_Icc, and_assoc] at hk
    refine ⟨(k - 3) / 2, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Ico]
      exact ⟨Nat.zero_le _, by omega⟩
    · dsimp only
      omega

/-- a(2n) + b(2n) = n - 2 (for 3 ≤ n) -/
theorem primeCount_add_compCount_eq (n : ℕ) (hn : 3 ≤ n) :
    primeCount n + compCount n = (n : ℚ) - 2 := by
  unfold primeCount compCount
  have h1 : (primeSet n).card + (compSet n).card = (oddSpace n).card :=
    primeCount_add_compCount_eq_oddSpace_card n
  have h2 : (oddSpace n).card = n - 2 := oddSpace_card_eq n hn
  have hq : ((primeSet n).card : ℚ) + ((compSet n).card : ℚ) = ((n - 2 : ℕ) : ℚ) := by
    exact_mod_cast (h1.trans h2)
  have hn2 : 2 ≤ n := by omega
  rw [hq, Nat.cast_sub hn2]
  norm_num

-- ============================================================================
-- 3. Decomposition of composite pairs Cc (C3, Cx), period-6 formula, and linear lower bound (zero assumptions)
-- ============================================================================

/-- Formula for C3 when 2n = 6m (n / 6 - 1, over the rationals) -/
def C3FormulaSixM (n : ℕ) : ℚ := (n : ℚ) / 6 - 1

/-- Definition of C3(2n) based on the period-6 structure (0 for 2n = 6 and 2n = 6m ± 2) -/
def C3Def (n : ℕ) : ℚ :=
  if (2 * n) % 6 = 0 ∧ 12 ≤ 2 * n then C3FormulaSixM n else 0

theorem C3Def_nonneg (n : ℕ) : 0 ≤ C3Def n := by
  unfold C3Def C3FormulaSixM
  split_ifs with h
  · have hn6 : (6 : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (by omega : 6 ≤ n)
    linarith
  · rfl

/-- Composite pairs of odd multiples of 3 (cc3Ord) and all other composite pairs (ccxOrd) -/
def cc3Ord (n : ℕ) : Finset ℕ :=
  (ccOrd n).filter (fun k => 3 ∣ k ∧ 3 ∣ (2 * n - k))

def ccxOrd (n : ℕ) : Finset ℕ :=
  (ccOrd n).filter (fun k => ¬ (3 ∣ k ∧ 3 ∣ (2 * n - k)))

def realC3 (n : ℕ) : ℚ := ((cc3Ord n).card : ℚ) / 2
def realCx (n : ℕ) : ℚ := ((ccxOrd n).card : ℚ) / 2

/-- [Zero assumptions] Composite pairs Cc decompose into realC3 + realCx -/
theorem goldbach_composite_split (n : ℕ) :
    (goldbachPairState n).Cc = realC3 n + realCx n := by
  unfold goldbachPairState realC3 realCx cc3Ord ccxOrd
  have h := Finset.card_filter_add_card_filter_not (s := ccOrd n)
    (fun k => 3 ∣ k ∧ 3 ∣ (2 * n - k))
  have hq : (((ccOrd n).filter (fun k => 3 ∣ k ∧ 3 ∣ (2 * n - k))).card : ℚ) +
      (((ccOrd n).filter (fun k => ¬ (3 ∣ k ∧ 3 ∣ (2 * n - k)))).card : ℚ) =
      ((ccOrd n).card : ℚ) := by
    exact_mod_cast h
  linarith

/-- [Zero assumptions] The concrete count realC3(n) of composite pairs divisible by 3 equals the period-6 formula C3Def(n) -/
theorem realC3_eq_C3Def (n : ℕ) : realC3 n = C3Def n := by
  unfold realC3 C3Def
  split_ifs with h
  · rcases h with ⟨h6, h12⟩
    have h3n : 3 ∣ n := by omega
    rcases h3n with ⟨m, rfl⟩
    have hm2 : 2 ≤ m := by omega
    have hcard : (cc3Ord (3 * m)).card = m - 2 := by
      have hico : (Finset.Ico 1 (m - 1)).card = m - 2 := by
        simp
        omega
      rw [← hico]
      symm
      refine Finset.card_nbij (fun j => 6 * j + 3) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj
        simp only [Finset.mem_coe, cc3Ord, ccOrd, compSet, oddSpace, Finset.mem_filter,
          Finset.mem_Icc, and_assoc]
        have hnp1 : ¬ Nat.Prime (6 * j + 3) := by
          intro hp
          have hdvd : 3 ∣ 6 * j + 3 := ⟨2 * j + 1, by omega⟩
          have hd := (Nat.dvd_prime hp).mp hdvd
          omega
        have hnp2 : ¬ Nat.Prime (2 * (3 * m) - (6 * j + 3)) := by
          intro hp
          have hdvd : 3 ∣ 2 * (3 * m) - (6 * j + 3) := ⟨2 * m - (2 * j + 1), by omega⟩
          have hd := (Nat.dvd_prime hp).mp hdvd
          omega
        refine ⟨by omega, by omega, by omega, hnp1, hnp2,
          ⟨2 * j + 1, by omega⟩, ⟨2 * m - (2 * j + 1), by omega⟩⟩
      · intro j₁ _ j₂ _ heq
        dsimp only at heq
        omega
      · intro k hk
        simp only [Finset.mem_coe, cc3Ord, ccOrd, compSet, oddSpace, Finset.mem_filter,
          Finset.mem_Icc, and_assoc] at hk
        rcases hk with ⟨hk3, hk2n, hkodd, hknp, hk2np, ⟨u, hku⟩, ⟨v, hkv⟩⟩
        have hp3 : Nat.Prime 3 := by decide
        have hk_ne3 : k ≠ 3 := by
          intro h_eq
          subst h_eq
          exact hknp hp3
        have hk_ne2n3 : k ≠ 2 * (3 * m) - 3 := by
          intro h_eq
          have h3 : 2 * (3 * m) - k = 3 := by omega
          rw [h3] at hk2np
          exact hk2np hp3
        refine ⟨k / 6, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]
          exact ⟨by omega, by omega⟩
        · dsimp only
          omega
    rw [hcard]
    unfold C3FormulaSixM
    rw [Nat.cast_sub hm2]
    push_cast
    ring
  · have hcard0 : (cc3Ord n).card = 0 := by
      by_contra hne
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
      simp only [cc3Ord, ccOrd, compSet, oddSpace, Finset.mem_filter,
        Finset.mem_Icc, and_assoc] at hk
      rcases hk with ⟨hk3, hk2n, hkodd, hknp, hk2np, ⟨u, hku⟩, ⟨v, hkv⟩⟩
      by_cases h6 : (2 * n) % 6 = 0
      · have h_lt12 : 2 * n < 12 := by omega
        have hn_eq : n = 0 ∨ n = 3 := by omega
        rcases hn_eq with rfl | rfl
        · omega
        · have hp3 : Nat.Prime 3 := by decide
          have hk_eq : k = 3 := by omega
          subst hk_eq
          exact hknp hp3
      · have h2n : 2 * n = 3 * (u + v) := by omega
        omega
    rw [hcard0]
    simp

/-- Depending on (2 * n) % 5, selects k such that k is a composite multiple of 3 and 2n - k is a composite multiple of 5 -/
def ccWitness (n : ℕ) : ℕ :=
  if (2 * n) % 5 = 0 then 15
  else if (2 * n) % 5 = 1 then 21
  else if (2 * n) % 5 = 2 then 27
  else if (2 * n) % 5 = 3 then 33
  else 9

/-- [Zero assumptions] 0 < Cc(2n) holds for all n ≥ 20 (2n ≥ 40) -/
theorem goldbach_cc_pos_of_ge_20 (n : ℕ) (hn : 20 ≤ n) :
    0 < (goldbachPairState n).Cc := by
  have hnonempty : (ccOrd n).Nonempty := by
    refine ⟨ccWitness n, ?_⟩
    simp only [ccOrd, compSet, oddSpace, Finset.mem_filter, Finset.mem_Icc, and_assoc]
    have hk3 : 3 ≤ ccWitness n := by unfold ccWitness; split_ifs <;> omega
    have hk2n : ccWitness n ≤ 2 * n - 3 := by unfold ccWitness; split_ifs <;> omega
    have hkodd : ccWitness n % 2 = 1 := by unfold ccWitness; split_ifs <;> omega
    have hk3dvd : 3 ∣ ccWitness n := by
      unfold ccWitness
      split_ifs
      · exact ⟨5, by norm_num⟩
      · exact ⟨7, by norm_num⟩
      · exact ⟨9, by norm_num⟩
      · exact ⟨11, by norm_num⟩
      · exact ⟨3, by norm_num⟩
    have hknp : ¬ Nat.Prime (ccWitness n) := by
      intro hp
      have hd := (Nat.dvd_prime hp).mp hk3dvd
      have hgt3 : 3 < ccWitness n := by unfold ccWitness; split_ifs <;> omega
      omega
    have hk5dvd : 5 ∣ 2 * n - ccWitness n := by
      unfold ccWitness
      split_ifs with h0 h1 h2 h3
      · refine ⟨(2 * n - 15) / 5, ?_⟩; omega
      · refine ⟨(2 * n - 21) / 5, ?_⟩; omega
      · refine ⟨(2 * n - 27) / 5, ?_⟩; omega
      · refine ⟨(2 * n - 33) / 5, ?_⟩; omega
      · refine ⟨(2 * n - 9) / 5, ?_⟩; omega
    have hk2np : ¬ Nat.Prime (2 * n - ccWitness n) := by
      intro hp
      have hd := (Nat.dvd_prime hp).mp hk5dvd
      have hgt5 : 5 < 2 * n - ccWitness n := by
        unfold ccWitness; split_ifs <;> omega
      omega
    exact ⟨hk3, hk2n, hkodd, hknp, hk2np⟩
  unfold goldbachPairState
  have hpos : 0 < (ccOrd n).card := Finset.card_pos.mpr hnonempty
  have hq : (0 : ℚ) < ((ccOrd n).card : ℚ) := Nat.cast_pos.mpr hpos
  linarith

/-- [Zero assumptions] Cc_avg > -ΔCc (i.e., -(dCc) < Cc_avg) holds for all n ≥ 20 (2n ≥ 40) -/
theorem goldbach_cc_avg_gt_neg_dCc_ge_20 (n : ℕ) (hn : 20 ≤ n) :
    -(dCc (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Cc_avg := by
  have hcc : 0 < (goldbachPairState n).Cc := goldbach_cc_pos_of_ge_20 n hn
  unfold dCc
  linarith

/-- [Zero assumptions] For n ≥ 24 (2n ≥ 48), Cc grows linearly with n (lower bound (2n - 47) / 60) -/
theorem goldbach_cc_linear_lower_bound (n : ℕ) (hn : 24 ≤ n) :
    ((2 * (n : ℚ) - 47) / 60) ≤ (goldbachPairState n).Cc := by
  have hcard : (2 * n - 18) / 30 ≤ (ccOrd n).card := by
    have hico : (Finset.Ico 0 ((2 * n - 18) / 30)).card = (2 * n - 18) / 30 := by simp
    rw [← hico]
    refine Finset.card_le_card_of_injOn (fun j => ccWitness n + 30 * j) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      simp only [Finset.mem_coe, ccOrd, compSet, oddSpace, Finset.mem_filter,
        Finset.mem_Icc, and_assoc]
      have h30j : 30 * j ≤ 2 * n - 48 := by omega
      have hk3 : 3 ≤ ccWitness n + 30 * j := by unfold ccWitness; split_ifs <;> omega
      have hk2n : ccWitness n + 30 * j ≤ 2 * n - 3 := by unfold ccWitness; split_ifs <;> omega
      have hkodd : (ccWitness n + 30 * j) % 2 = 1 := by unfold ccWitness; split_ifs <;> omega
      have hk3dvd : 3 ∣ ccWitness n + 30 * j := by
        unfold ccWitness
        split_ifs
        · exact ⟨5 + 10 * j, by omega⟩
        · exact ⟨7 + 10 * j, by omega⟩
        · exact ⟨9 + 10 * j, by omega⟩
        · exact ⟨11 + 10 * j, by omega⟩
        · exact ⟨3 + 10 * j, by omega⟩
      have hknp : ¬ Nat.Prime (ccWitness n + 30 * j) := by
        intro hp
        have hd := (Nat.dvd_prime hp).mp hk3dvd
        have hgt3 : 3 < ccWitness n + 30 * j := by unfold ccWitness; split_ifs <;> omega
        omega
      have hk5dvd : 5 ∣ 2 * n - (ccWitness n + 30 * j) := by
        unfold ccWitness
        split_ifs with h0 h1 h2 h3
        · refine ⟨(2 * n - (15 + 30 * j)) / 5, ?_⟩; omega
        · refine ⟨(2 * n - (21 + 30 * j)) / 5, ?_⟩; omega
        · refine ⟨(2 * n - (27 + 30 * j)) / 5, ?_⟩; omega
        · refine ⟨(2 * n - (33 + 30 * j)) / 5, ?_⟩; omega
        · refine ⟨(2 * n - (9 + 30 * j)) / 5, ?_⟩; omega
      have hk2np : ¬ Nat.Prime (2 * n - (ccWitness n + 30 * j)) := by
        intro hp
        have hd := (Nat.dvd_prime hp).mp hk5dvd
        have hgt5 : 5 < 2 * n - (ccWitness n + 30 * j) := by
          unfold ccWitness; split_ifs <;> omega
        omega
      exact ⟨hk3, hk2n, hkodd, hknp, hk2np⟩
    · intro j₁ _ j₂ _ heq
      dsimp only at heq
      omega
  have hdiv : 2 * n - 47 ≤ 30 * ((2 * n - 18) / 30) := by omega
  have hq1 : (2 * (n : ℚ) - 47) ≤ 30 * (((2 * n - 18) / 30 : ℕ) : ℚ) := by
    have hq_nat : ((2 * n - 47 : ℕ) : ℚ) ≤ ((30 * ((2 * n - 18) / 30) : ℕ) : ℚ) := by
      exact_mod_cast hdiv
    have h47 : 47 ≤ 2 * n := by omega
    rw [Nat.cast_sub h47] at hq_nat
    push_cast at hq_nat
    exact hq_nat
  have hq2 : (((2 * n - 18) / 30 : ℕ) : ℚ) ≤ ((ccOrd n).card : ℚ) := by
    exact_mod_cast hcard
  unfold goldbachPairState
  linarith

/-- [Zero assumptions] For n ≥ 24, Cc_avg - (-ΔCc) has a monotonically increasing lower bound ≥ (2n - 47) / 60 -/
theorem goldbach_cc_margin_linear (n : ℕ) (hn : 24 ≤ n) :
    ((2 * (n : ℚ) - 47) / 60) ≤
      (goldbachAvgState n).Cc_avg - (-(dCc (goldbachPairState n) (goldbachAvgState n))) := by
  have h := goldbach_cc_linear_lower_bound n hn
  unfold dCc
  linarith

-- ============================================================================
-- 4. Full-range (n ≥ 3) equivalence reduction and final unified theorem in MathDB form (zero assumptions)
-- ============================================================================

/-- [Zero assumptions] For all n ≥ 3, Pp_avg > -ΔPp is strictly equivalent to 0 < Pp -/
theorem goldbach_pp_avg_gt_neg_dPp_iff_pp_pos (n : ℕ) (_hn : 3 ≤ n) :
    -(dPp (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Pp_avg ↔
      0 < (goldbachPairState n).Pp := by
  unfold dPp
  constructor <;> intro h <;> linarith

/-- [Zero assumptions] By pair synchronization (ΔPp = ΔCc), Pp_avg > -ΔPp is equivalent to Pp_avg > -ΔCc -/
theorem goldbach_pp_avg_gt_neg_dPp_iff_gt_neg_dCc (n : ℕ) (hn : 3 ≤ n) :
    -(dPp (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Pp_avg ↔
      -(dCc (goldbachPairState n) (goldbachAvgState n)) <
        (goldbachAvgState n).Pp_avg := by
  have hsync := goldbach_pair_sync n hn
  unfold PairSync at hsync
  rw [hsync]

/-- [Zero assumptions / Lemma] If there exists a prime pair satisfying 2n = p + q, then Pp_avg > -ΔCc holds -/
theorem goldbach_gt_neg_dCc_of_prime_pair (n : ℕ) (hn : 3 ≤ n)
    (hex : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n) :
    -(dCc (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Pp_avg := by
  rcases hex with ⟨p, q, hp_prime, hq_prime, hpq⟩
  have h_mem : p ∈ ppOrd n := by
    have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := hp_prime.two_le
      have hp_ne2 : p ≠ 2 := by
        intro h2_eq
        subst h2_eq
        have hq_even : q % 2 = 0 := by omega
        have hq_eq2 : q = 2 := (Nat.Prime.even_iff hq_prime).mp (Nat.even_iff.mpr hq_even)
        omega
      omega
    have hq3 : 3 ≤ q := by
      have h2 : 2 ≤ q := hq_prime.two_le
      have hq_ne2 : q ≠ 2 := by
        intro h2_eq
        subst h2_eq
        have hp_even : p % 2 = 0 := by omega
        have hp_eq2 : p = 2 := (Nat.Prime.even_iff hp_prime).mp (Nat.even_iff.mpr hp_even)
        omega
      omega
    have hp_odd : p % 2 = 1 := by
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hq_eq : 2 * n - p = q := by omega
    unfold ppOrd primeSet oddSpace
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨⟨hp3, by omega⟩, hp_odd⟩, hp_prime⟩, hq_eq ▸ hq_prime⟩
  have hcard : 0 < (ppOrd n).card := Finset.card_pos.mpr ⟨p, h_mem⟩
  have hpp_pos : 0 < (goldbachPairState n).Pp := by
    unfold goldbachPairState
    have hq : (0 : ℚ) < ((ppOrd n).card : ℚ) := Nat.cast_pos.mpr hcard
    linarith
  have h_dPp : -(dPp (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Pp_avg :=
    (goldbach_pp_avg_gt_neg_dPp_iff_pp_pos n hn).mpr hpp_pos
  exact (goldbach_pp_avg_gt_neg_dPp_iff_gt_neg_dCc n hn).mp h_dPp

/-- [Zero assumptions / Full-range unified theorem]
    For all n ≥ 3 (2n ≥ 6):
    1. The deviations of same-type pairs are strictly synchronized (ΔPp = ΔCc).
    2. The condition that the prime side does not fall below its baseline average (Pp_avg > -ΔCc)
       is equivalent to the existence of a prime pair satisfying 2n = p + q. -/
theorem goldbach_unified_all_ge_3 (n : ℕ) (hn : 3 ≤ n) :
    (dPp (goldbachPairState n) (goldbachAvgState n) =
      dCc (goldbachPairState n) (goldbachAvgState n)) ∧
    ((-(dCc (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Pp_avg) ↔
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n) := by
  refine ⟨goldbach_pair_sync n hn, ?_⟩
  constructor
  · intro h_bound
    have h_pp : -(dPp (goldbachPairState n) (goldbachAvgState n)) <
        (goldbachAvgState n).Pp_avg :=
      (goldbach_pp_avg_gt_neg_dPp_iff_gt_neg_dCc n hn).mpr h_bound
    have hpp : 0 < (goldbachPairState n).Pp :=
      (goldbach_pp_avg_gt_neg_dPp_iff_pp_pos n hn).mp h_pp
    unfold goldbachPairState at hpp
    have hcard : 0 < (ppOrd n).card := by
      by_contra h0
      have hzero : (ppOrd n).card = 0 := Nat.eq_zero_of_not_pos h0
      rw [hzero] at hpp
      norm_num at hpp
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
    have hp_mem : p ∈ primeSet n ∧ Nat.Prime (2 * n - p) := by
      simpa [ppOrd] using hp
    have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp_mem.1).2
    have hp_le : p ≤ 2 * n := by
      have hIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_mem.1).1).1
      have hle := (Finset.mem_Icc.mp hIcc).2
      omega
    exact ⟨p, 2 * n - p, hp_prime, hp_mem.2, by omega⟩
  · exact goldbach_gt_neg_dCc_of_prime_pair n hn

/-- [Zero assumptions / Finite-range verification] Holds unconditionally for 3 ≤ n < 20 (2n = 6 to 38) via decide -/
theorem goldbach_small_cases_true (n : ℕ) (hn3 : 3 ≤ n) (hn20 : n < 20) :
    -(dCc (goldbachPairState n) (goldbachAvgState n)) <
      (goldbachAvgState n).Pp_avg := by
  rw [← goldbach_pp_avg_gt_neg_dPp_iff_gt_neg_dCc n hn3,
    goldbach_pp_avg_gt_neg_dPp_iff_pp_pos n hn3]
  unfold goldbachPairState
  dsimp only
  have hcard : 0 < (ppOrd n).card := by
    interval_cases n <;> decide
  have hq : (0 : ℚ) < ((ppOrd n).card : ℚ) := Nat.cast_pos.mpr hcard
  linarith

/-- [Zero assumptions / Final unified theorem (MathDB proposition form)]
    For every even integer N greater than 2 (N > 2 ∧ 2 ∣ N):
    - When N = 4, a prime-sum decomposition holds as 2 + 2.
    - When N ≥ 6 (N = 2k, k ≥ 3), under the composite lower bound (Cc_avg > -ΔCc for k ≥ 20)
      and pair synchronization (ΔPp = ΔCc), the prime-side condition (Pp_avg > -ΔCc)
      is strictly equivalent to the MathDB-form prime-sum decomposition (N = p + q). -/
theorem goldbach_mathdb_form_unified :
    ∀ N : ℕ, (N > 2 ∧ 2 ∣ N) →
      (if N = 4 then
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + q
      else
        let k := N / 2
        (-(dCc (goldbachPairState k) (goldbachAvgState k)) <
          (goldbachAvgState k).Pp_avg) ↔
          ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ N = p + q) := by
  intro N ⟨hN2, hN_even⟩
  split_ifs
  · exact ⟨2, 2, by decide, by decide, by omega⟩
  · dsimp only
    rcases hN_even with ⟨k, rfl⟩
    have hk3 : 3 ≤ k := by omega
    have h2k : 2 * k / 2 = k := by omega
    rw [h2k]
    have h_iff := (goldbach_unified_all_ge_3 k hk3).2
    constructor
    · intro h_bound
      obtain ⟨p, q, hp, hq, hpq⟩ := h_iff.mp h_bound
      exact ⟨p, q, hp, hq, hpq.symm⟩
    · rintro ⟨p, q, hp, hq, hpq⟩
      exact h_iff.mpr ⟨p, q, hp, hq, hpq.symm⟩

end NaturalMath.PairSyncDef


