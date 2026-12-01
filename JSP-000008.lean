import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section

namespace Disp

open Finset BigOperators

def aN (p T : ℝ) : ℝ := p * T
def bN (p T : ℝ) : ℝ := (1 - p) * T
def Pavg (p T : ℝ) : ℝ := p ^ 2 * T / 2
def Cavg (p T : ℝ) : ℝ := (1 - p) ^ 2 * T / 2
def Mavg (p T : ℝ) : ℝ := p * (1 - p) * T

theorem ab_sum (p T : ℝ) : aN p T + bN p T = T := by
  unfold aN bN; ring

theorem Mavg_eq (p T : ℝ) :
    Mavg p T = aN p T - 2 * Pavg p T := by
  unfold Mavg aN Pavg; ring

def dMg (p T : ℝ) : ℝ := aN p T - Mavg p T

theorem dMg_eq_two_Pavg (p T : ℝ) :
    dMg p T = 2 * Pavg p T := by
  unfold dMg
  have h := Mavg_eq p T
  linarith

structure Sync (p T Pp Cp Mp : ℝ) : Prop where
  total : Pp + Cp + Mp = T / 2
  sync  : Cp - Pp = (bN p T - aN p T) / 2

theorem Mp_eq (p T Pp Cp Mp : ℝ) (h : Sync p T Pp Cp Mp) :
    Mp = aN p T - 2 * Pp := by
  have h1 := h.total
  have h2 := h.sync
  have h3 := ab_sum p T
  linarith

theorem valley_not_reach (p T Pp Cp Mp : ℝ)
    (h : Sync p T Pp Cp Mp)
    (hU : Mp - Mavg p T < 2 * Pavg p T) :
    Mp < aN p T ∧ 0 < Pp := by
  have h1 := Mp_eq p T Pp Cp Mp h
  have h2 := Mavg_eq p T
  constructor <;> linarith

def clearance (a b : ℝ) : ℝ :=
  (b - a) / 2 - a * b / (a + b)

theorem clearance_eq_sub_Mavg (p T : ℝ) (hT : T ≠ 0) :
    clearance (aN p T) (bN p T) =
      (bN p T - aN p T) / 2 - Mavg p T := by
  unfold clearance aN bN Mavg
  have hab : p * T + (1 - p) * T = T := by ring
  rw [hab]
  field_simp

theorem valley_not_reach_of_clearance
    (p T Pp Cp Mp : ℝ) (hT : 0 < T)
    (h : Sync p T Pp Cp Mp)
    (h_clear : clearance (aN p T) (bN p T) < Cp - Mavg p T) :
    Mp < aN p T ∧ 0 < Pp := by
  have hTne : T ≠ 0 := ne_of_gt hT
  have hcl := clearance_eq_sub_Mavg p T hTne
  have h1 := h.total
  have h2 := h.sync
  have h3 := ab_sum p T
  have hM := Mavg_eq p T
  constructor <;> linarith

/-- Theorem guaranteeing that the margin buffer 2 * Pavg (= a^2 / T) > 1
    from the Chebyshev-type lower bound c * (T / log T) ≤ a -/
theorem buffer_exceeds_one_of_chebyshev
    (p T c : ℝ)
    (hT : 1 < T) (hc : 0 < c)
    (hCheb : c * (T / Real.log T) ≤ aN p T)
    (hLarge : (Real.log T) ^ 2 < c ^ 2 * T) :
    1 < 2 * Pavg p T := by
  have hlog : 0 < Real.log T := Real.log_pos hT
  have hTpos : 0 < T := by linarith
  have hLsq : 0 < (Real.log T) ^ 2 := sq_pos_of_pos hlog
  have hnonneg : 0 ≤ c * (T / Real.log T) := by positivity
  have hsq :
      (c * (T / Real.log T)) ^ 2 ≤ (aN p T) ^ 2 :=
    pow_le_pow_left₀ hnonneg hCheb 2
  have hPeq : 2 * Pavg p T = (aN p T) ^ 2 / T := by
    unfold Pavg aN
    field_simp
  have hdiv :
      (c * (T / Real.log T)) ^ 2 / T ≤
        (aN p T) ^ 2 / T :=
    div_le_div_of_nonneg_right hsq (le_of_lt hTpos)
  have hsimp :
      (c * (T / Real.log T)) ^ 2 / T =
        c ^ 2 * T / (Real.log T) ^ 2 := by
    field_simp
  have hgt1 : 1 < c ^ 2 * T / (Real.log T) ^ 2 :=
    (one_lt_div hLsq).mpr hLarge
  linarith

end Disp

namespace GoldbachBridge

open Finset

def oddSet (N : ℕ) : Finset ℕ := (Finset.Icc 3 (N - 3)).filter Odd
def primeSet (N : ℕ) : Finset ℕ := (oddSet N).filter Nat.Prime
def compSet (N : ℕ) : Finset ℕ := (oddSet N).filter (fun x => ¬ Nat.Prime x)

def Pp_ord (N : ℕ) : ℕ := ((primeSet N).filter (fun x => N - x ∈ primeSet N)).card
def Cp_ord (N : ℕ) : ℕ := ((compSet N).filter (fun x => N - x ∈ compSet N)).card
def Mp_ord (N : ℕ) : ℕ := ((primeSet N).filter (fun x => N - x ∈ compSet N)).card

def T_val (N : ℕ) : ℝ := (oddSet N).card
def a_val (N : ℕ) : ℝ := (primeSet N).card
def b_val (N : ℕ) : ℝ := (compSet N).card
def p_val (N : ℕ) : ℝ := a_val N / T_val N

def Pp_real (N : ℕ) : ℝ := (Pp_ord N : ℝ) / 2
def Cp_real (N : ℕ) : ℝ := (Cp_ord N : ℝ) / 2
def Mp_real (N : ℕ) : ℝ := (Mp_ord N : ℝ)

lemma card_filter_split (s : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] :
    s.card = (s.filter P).card +
      (s.filter (fun x => ¬ P x)).card := by
  have hunion :
      s.filter P ∪ s.filter (fun x => ¬ P x) = s := by
    ext x; simp only [mem_union, mem_filter]; tauto
  have hdisj :
      Disjoint (s.filter P) (s.filter (fun x => ¬ P x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter] at hx1 hx2
    exact hx2.2 hx1.2
  conv_lhs => rw [← hunion]
  exact Finset.card_union_of_disjoint hdisj

lemma mem_oddSet_sub {N x : ℕ} (hEven : Even N)
    (hx : x ∈ oddSet N) : N - x ∈ oddSet N := by
  simp only [oddSet, mem_filter, mem_Icc] at hx ⊢
  rcases hx with ⟨⟨h3, hN3⟩, hOdd⟩
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rcases hEven with ⟨k, rfl⟩
  rcases hOdd with ⟨m, rfl⟩
  exact ⟨k - m - 1, by omega⟩

lemma sub_sub_oddSet {N x : ℕ} (hx : x ∈ oddSet N) :
    N - (N - x) = x := by
  simp only [oddSet, mem_filter, mem_Icc] at hx
  omega

lemma T_eq_a_add_b (N : ℕ) :
    T_val N = a_val N + b_val N := by
  unfold T_val a_val b_val primeSet compSet
  exact_mod_cast card_filter_split (oddSet N) Nat.Prime

lemma a_eq_two_Pp_add_Mp {N : ℕ} (hEven : Even N) :
    a_val N = 2 * Pp_real N + Mp_real N := by
  unfold a_val Pp_real Mp_real Pp_ord Mp_ord primeSet compSet
  set P := (oddSet N).filter Nat.Prime
  have hsplit := card_filter_split P (fun x => N - x ∈ P)
  have hneg : (P.filter (fun x => N - x ∉ P)) =
      (P.filter (fun x =>
        N - x ∈ (oddSet N).filter
          (fun y => ¬ Nat.Prime y))) := by
    ext x
    simp only [P, mem_filter]
    constructor
    · rintro ⟨⟨hxU, hxP⟩, hnot⟩
      have hmem := mem_oddSet_sub hEven hxU
      refine ⟨⟨hxU, hxP⟩, hmem, ?_⟩
      intro hsubP
      exact hnot ⟨hmem, hsubP⟩
    · rintro ⟨⟨hxU, hxP⟩, _, hsubNP⟩
      refine ⟨⟨hxU, hxP⟩, ?_⟩
      intro hsubP
      exact hsubNP hsubP.2
  rw [hneg] at hsplit
  have hcast : (P.card : ℝ) =
      ((P.filter (fun x => N - x ∈ P)).card : ℝ) +
      ((P.filter (fun x => N - x ∈
        (oddSet N).filter
          (fun y => ¬ Nat.Prime y))).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

lemma b_eq_two_Cp_add_Mp {N : ℕ} (hEven : Even N) :
    b_val N = 2 * Cp_real N + Mp_real N := by
  unfold b_val Cp_real Mp_real Cp_ord Mp_ord primeSet compSet
  set P := (oddSet N).filter Nat.Prime
  set C := (oddSet N).filter (fun x => ¬ Nat.Prime x)
  have hsplit := card_filter_split C (fun x => N - x ∈ C)
  have hneg :
      (C.filter (fun x => N - x ∉ C)) =
      (C.filter (fun x => N - x ∈ P)) := by
    ext x
    simp only [C, P, mem_filter]
    constructor
    · rintro ⟨⟨hxU, hxNP⟩, hnot⟩
      have hmem := mem_oddSet_sub hEven hxU
      refine ⟨⟨hxU, hxNP⟩, hmem, ?_⟩
      by_contra hsubNP
      exact hnot ⟨hmem, hsubNP⟩
    · rintro ⟨⟨hxU, hxNP⟩, _, hsubP⟩
      refine ⟨⟨hxU, hxNP⟩, ?_⟩
      intro hsubC
      exact hsubC.2 hsubP
  have hsymm :
      (C.filter (fun x => N - x ∈ P)).card =
      (P.filter (fun x => N - x ∈ C)).card := by
    refine Finset.card_bij (fun x _ => N - x) ?_ ?_ ?_
    · intro x hx
      simp only [C, P, mem_filter] at hx ⊢
      have hxU : x ∈ oddSet N := hx.1.1
      have hmem := mem_oddSet_sub hEven hxU
      refine ⟨⟨hmem, hx.2.2⟩, ?_, ?_⟩
      · rw [sub_sub_oddSet hxU]; exact hxU
      · rw [sub_sub_oddSet hxU]; exact hx.1.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [C, mem_filter] at hx₁ hx₂
      have h1 := sub_sub_oddSet hx₁.1.1
      have h2 := sub_sub_oddSet hx₂.1.1
      rw [heq] at h1
      linarith
    · intro y hy
      simp only [C, P, mem_filter] at hy
      have hyU : y ∈ oddSet N := hy.1.1
      refine ⟨N - y, ?_, sub_sub_oddSet hyU⟩
      simp only [C, P, mem_filter]
      have hmem := mem_oddSet_sub hEven hyU
      refine ⟨⟨hmem, hy.2.2⟩, ?_, ?_⟩
      · rw [sub_sub_oddSet hyU]; exact hyU
      · rw [sub_sub_oddSet hyU]; exact hy.1.2
  rw [hneg, hsymm] at hsplit
  have hcast : (C.card : ℝ) =
      ((C.filter (fun x => N - x ∈ C)).card : ℝ) +
      ((P.filter (fun x => N - x ∈ C)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

theorem discrete_sync {N : ℕ} (hEven : Even N)
    (hT : 0 < T_val N) :
    Disp.Sync (p_val N) (T_val N)
      (Pp_real N) (Cp_real N) (Mp_real N) := by
  have ha : Disp.aN (p_val N) (T_val N) = a_val N := by
    unfold Disp.aN p_val; field_simp
  have hb : Disp.bN (p_val N) (T_val N) = b_val N := by
    unfold Disp.bN p_val
    have hTab := T_eq_a_add_b N
    have hne : T_val N ≠ 0 := ne_of_gt hT
    field_simp; linarith
  have hTab := T_eq_a_add_b N
  have ha_eq := a_eq_two_Pp_add_Mp hEven
  have hb_eq := b_eq_two_Cp_add_Mp hEven
  refine ⟨?_, ?_⟩
  · linarith
  · rw [ha, hb]; linarith

theorem exists_distinct_prime_pair_of_Pp_pos {N : ℕ}
    (hN2 : ¬ Nat.Prime (N / 2)) (hPp : 0 < Pp_real N) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧
      p ≠ q ∧ p + q = N := by
  unfold Pp_real Pp_ord at hPp
  have hcard : 0 <
      ((primeSet N).filter
        (fun x => N - x ∈ primeSet N)).card := by
    exact_mod_cast
      (by linarith : (0 : ℝ) <
        ((primeSet N).filter
          (fun x => N - x ∈ primeSet N)).card)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard
  simp only [mem_filter, primeSet, oddSet, mem_Icc] at hx
  have hneq : x ≠ N - x := by
    intro heq
    have hxN2 : x = N / 2 := by omega
    rw [hxN2] at hx
    exact hN2 hx.1.2
  refine ⟨x, N - x, hx.1.2, hx.2.2, hneq, by omega⟩

/-- Chebyshev-type prime lower bound condition:
    For all even N ≥ N₀, c * (T / log T) ≤ a and (log T)^2 < c^2 * T -/
def ChebyshevBufferCondition (N₀ : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ N : ℕ, N₀ ≤ N → Even N →
      1 < T_val N ∧
      c * (T_val N / Real.log (T_val N)) ≤ a_val N ∧
      (Real.log (T_val N)) ^ 2 < c ^ 2 * T_val N

/-- Buffer capacity 2 * Pavg > 1 absorbs integer oscillations
    and satisfies the clearance condition -/
def BufferAbsorbsOscillation (N₀ : ℕ) : Prop :=
  ∀ N : ℕ, N₀ ≤ N → Even N → ¬ Nat.Prime (N / 2) →
    1 < 2 * Disp.Pavg (p_val N) (T_val N) →
    Disp.clearance (a_val N) (b_val N) <
      Cp_real N - Disp.Mavg (p_val N) (T_val N)

/-- Standard statement of Goldbach's Conjecture in MathDB -/
def MathDB_GoldbachConjecture : Prop :=
  ∀ n : ℕ, n > 2 ∧ 2 ∣ n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

/-- Final combined theorem:
    The Chebyshev lower bound (ChebyshevBufferCondition 8) and
    buffer absorption (BufferAbsorbsOscillation 8) imply
    Goldbach's Conjecture in MathDB form -/
theorem mathdb_goldbach_of_chebyshev
    (hCheb : ChebyshevBufferCondition 8)
    (hAbsorb : BufferAbsorbsOscillation 8) :
    MathDB_GoldbachConjecture := by
  intro n ⟨hn2, hdiv2⟩
  have hEven : Even n := even_iff_two_dvd.mpr hdiv2
  by_cases h4 : n = 4
  · subst h4
    exact ⟨2, 2, by decide, by decide, rfl⟩
  by_cases h6 : n = 6
  · subst h6
    exact ⟨3, 3, by decide, by decide, rfl⟩
  have hn8 : 8 ≤ n := by omega
  by_cases hHalfPrime : Nat.Prime (n / 2)
  · refine ⟨n / 2, n / 2, hHalfPrime, hHalfPrime, ?_⟩
    omega
  · obtain ⟨c, hc, hC⟩ := hCheb
    obtain ⟨hT1, hClow, hClarge⟩ := hC n hn8 hEven
    have hT : 0 < T_val n := by linarith
    have ha : Disp.aN (p_val n) (T_val n) = a_val n := by
      unfold Disp.aN p_val; field_simp
    have hb : Disp.bN (p_val n) (T_val n) = b_val n := by
      unfold Disp.bN p_val
      have hTab := T_eq_a_add_b n
      have hTne : T_val n ≠ 0 := ne_of_gt hT
      field_simp; linarith
    rw [← ha] at hClow
    have hBuf : 1 < 2 * Disp.Pavg (p_val n) (T_val n) :=
      Disp.buffer_exceeds_one_of_chebyshev
        (p_val n) (T_val n) c hT1 hc hClow hClarge
    have hSync := discrete_sync hEven hT
    have hClear := hAbsorb n hn8 hEven hHalfPrime hBuf
    rw [← ha, ← hb] at hClear
    have hReach :=
      Disp.valley_not_reach_of_clearance
        (p_val n) (T_val n) (Pp_real n) (Cp_real n)
        (Mp_real n) hT hSync hClear
    obtain ⟨p, q, hp, hq, _, hpq⟩ :=
      exists_distinct_prime_pair_of_Pp_pos hHalfPrime hReach.2
    exact ⟨p, q, hp, hq, hpq.symm⟩

#print axioms Disp.buffer_exceeds_one_of_chebyshev
#print axioms Disp.valley_not_reach_of_clearance
#print axioms discrete_sync
#print axioms mathdb_goldbach_of_chebyshev

end GoldbachBridge

end
