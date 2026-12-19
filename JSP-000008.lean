set_option autoImplicit false

namespace UniformOneOverPProof

def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def GoldbachConjecture : Prop :=
  ∀ n : Nat, 2 < n → (2 ∣ n) → ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ n = p + q

def GoldbachAt (n : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ n = p + q

def hasDivisorUpTo : Nat → Nat → Bool
  | _, 0 => false
  | _, 1 => false

  | p, d + 2 => (p % (d + 2) == 0) || hasDivisorUpTo p (d + 1)

def sievePred (k x : Nat) : Bool :=
  (1 < x) && !(hasDivisorUpTo x (Nat.min (2 * k + 3) (x - 1)))

def count1 : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | m + 1, P => count1 m P + (if P (m + 1) then 1 else 0)

theorem count1_congr : ∀ (m : Nat) (P Q : Nat → Bool),
    (∀ x, 1 ≤ x → x ≤ m → P x = Q x) → count1 m P = count1 m Q
  | 0, _, _, _ => rfl
  | m + 1, P, Q, h => by
    simp only [count1]
    rw [count1_congr m P Q (fun x h1 h2 => h x h1 (Nat.le_succ_of_le h2)),
        h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_refl _)]

theorem bool_split_step (b1 b2 : Bool) :
    (if b1 = true then (1 : Nat) else 0) =
      (if (b1 && b2) = true then 1 else 0) + (if (b1 && !b2) = true then 1 else 0) := by
  cases b1 <;> cases b2 <;> rfl

theorem add4_rearrange (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c,
      Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

theorem count1_split (m : Nat) (P Q : Nat → Bool) :
    count1 m P = count1 m (fun x => P x && Q x) + count1 m (fun x => P x && !(Q x)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [count1]
    rw [ih, bool_split_step (P (m + 1)) (Q (m + 1))]
    exact add4_rearrange _ _ _ _

theorem count1_shift (m : Nat) (P : Nat → Bool) :
    count1 m (fun x => P (x + 1)) + (if P 1 then 1 else 0) = count1 (m + 1) P := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [count1]
    rw [Nat.add_right_comm, ih]
    rfl

theorem count1_symm : ∀ (m : Nat) (P : Nat → Bool),
    count1 m (fun x => P (m + 1 - x)) = count1 m P
  | 0, _ => rfl
  | m + 1, P => by
    simp only [count1, Nat.add_sub_cancel_left]
    have hcongr : count1 m (fun x => P (m + 1 + 1 - x)) =
                  count1 m (fun x => P ((m + 1 - x) + 1)) := by
      apply count1_congr
      intro x _ hx
      rw [Nat.succ_sub (Nat.le_succ_of_le hx)]
    rw [hcongr, count1_symm m (fun y => P (y + 1)), count1_shift]
    rfl

theorem nat_sync_id (Pp Cc M : Nat) :
    ((Pp + M) + (Cc + M)) * Pp + (Cc + M) * (Cc + M) =
    ((Pp + M) + (Cc + M)) * Cc + (Pp + M) * (Pp + M) := by
  simp only [Nat.right_distrib, Nat.left_distrib]
  ac_rfl

theorem int_sub_eq_sub (x y z w : Int) (h : x + z = y + w) : x - w = y - z := by
  omega

structure StageState where
  a : Int
  b : Int
  Pp : Int
  Cc : Int
  deriving DecidableEq, Repr

def concreteStage (k n : Nat) : StageState :=
  let P := sievePred k
  let m := n - 1
  { a := Int.ofNat (count1 m P)
    b := Int.ofNat (count1 m (fun x => !(P x)))
    Pp := Int.ofNat (count1 m (fun x => P x && P (n - x)))
    Cc := Int.ofNat (count1 m (fun x => !(P x) && !(P (n - x)))) }

def dPpScaled (s : StageState) : Int := (s.a + s.b) * s.Pp - s.a * s.a
def dCcScaled (s : StageState) : Int := (s.a + s.b) * s.Cc - s.b * s.b

def HasSync (s : StageState) : Prop := dPpScaled s = dCcScaled s
def Envelope (s : StageState) : Prop := -(dCcScaled s) < s.a * s.a

/-! ### 1. Synchronization of 1/p fluctuations across all stages k and equivalence reduction -/

theorem sync_all_stages (k n : Nat) (hn : 2 < n) : HasSync (concreteStage k n) := by
  unfold HasSync dPpScaled dCcScaled concreteStage
  dsimp only
  have h1lt2 : 1 < 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_trans h1lt2 hn))
  let m := n - 1
  let P := sievePred k
  have ha : count1 m P = count1 m (fun x => P x && P (n - x)) + count1 m (fun x => P x && !(P (n - x))) :=
    count1_split m P (fun x => P (n - x))
  have hb : count1 m (fun x => !(P x)) =
      count1 m (fun x => !(P x) && !(P (n - x))) + count1 m (fun x => !(P x) && P (n - x)) := by
    have hb0 := count1_split m (fun x => !(P x)) (fun x => !(P (n - x)))
    have hc : count1 m (fun x => !(P x) && !(!(P (n - x)))) =
              count1 m (fun x => !(P x) && P (n - x)) :=
      count1_congr m _ _ (fun x _ _ => by rw [Bool.not_not])
    rw [hc] at hb0; exact hb0
  have hM : count1 m (fun x => P x && !(P (n - x))) =
            count1 m (fun x => !(P x) && P (n - x)) := by
    have hsym := count1_symm m (fun x => !(P x) && P (n - x))
    have hc : count1 m (fun x => !(P (m + 1 - x)) && P (n - (m + 1 - x))) =
              count1 m (fun x => P x && !(P (n - x))) := by
      apply count1_congr
      intro x _ hx
      rw [hn_eq, Nat.sub_sub_self (Nat.le_trans hx (Nat.sub_le n 1)), Bool.and_comm]
    rw [hc] at hsym; exact hsym
  change (Int.ofNat (count1 m P) + Int.ofNat (count1 m (fun x => !(P x)))) *
         Int.ofNat (count1 m (fun x => P x && P (n - x))) -
         Int.ofNat (count1 m P) * Int.ofNat (count1 m P) =
         (Int.ofNat (count1 m P) + Int.ofNat (count1 m (fun x => !(P x)))) *
         Int.ofNat (count1 m (fun x => !(P x) && !(P (n - x)))) -
         Int.ofNat (count1 m (fun x => !(P x))) * Int.ofNat (count1 m (fun x => !(P x)))
  rw [ha, hb, hM]
  generalize count1 m (fun x => P x && P (n - x)) = Pp
  generalize count1 m (fun x => !(P x) && !(P (n - x))) = Cc
  generalize count1 m (fun x => !(P x) && P (n - x)) = M
  have hint := congrArg Int.ofNat (nat_sync_id Pp Cc M)
  change (Int.ofNat (Pp + M) + Int.ofNat (Cc + M)) * Int.ofNat Pp +
         Int.ofNat (Cc + M) * Int.ofNat (Cc + M) =
         (Int.ofNat (Pp + M) + Int.ofNat (Cc + M)) * Int.ofNat Cc +
         Int.ofNat (Pp + M) * Int.ofNat (Pp + M) at hint
  exact int_sub_eq_sub _ _ _ _ hint

theorem equivalence_all_stages (k n : Nat) (hn : 2 < n) :
    Envelope (concreteStage k n) ↔
      0 < (concreteStage k n).a + (concreteStage k n).b ∧ 0 < (concreteStage k n).Pp := by
  have hSync := sync_all_stages k n hn
  unfold Envelope HasSync dPpScaled dCcScaled at *
  rw [← hSync, Int.neg_sub]
  constructor
  · intro h
    have h1 := Int.sub_lt_iff.mp h
    rw [← Int.add_zero ((concreteStage k n).a * (concreteStage k n).a)] at h1
    have hmul := Int.lt_of_add_lt_add_left h1
    have h1lt2 : 1 < 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
    have hsum_pos : 0 < (concreteStage k n).a + (concreteStage k n).b := by
      unfold concreteStage; dsimp only
      have hab : count1 (n - 1) (sievePred k) + count1 (n - 1) (fun x => !(sievePred k x)) = n - 1 := by
        have hsp := count1_split (n - 1) (fun _ => true) (sievePred k)
        simp only [Bool.true_and] at hsp; rw [← hsp]
        induction (n - 1) with
        | zero => rfl
        | succ d ih => simp only [count1, ih]; rfl
      change (0 : Int) < Int.ofNat (count1 (n - 1) (sievePred k) + count1 (n - 1) (fun x => !(sievePred k x)))
      rw [hab]
      exact Int.ofNat_lt.mpr (Nat.sub_pos_of_lt (Nat.lt_trans h1lt2 hn))
    refine ⟨hsum_pos, ?_⟩
    cases hPp : (concreteStage k n).Pp with
    | ofNat m =>
      cases m with
      | zero =>
        rw [hPp] at hmul
        change (0 : Int) < ((concreteStage k n).a + (concreteStage k n).b) * 0 at hmul
        rw [Int.mul_zero] at hmul
        exact False.elim (Int.lt_irrefl 0 hmul)
      | succ m' => exact Int.ofNat_lt.mpr (Nat.zero_lt_succ m')
    | negSucc m => unfold concreteStage at hPp; cases hPp
  · rintro ⟨hsum_pos, hPp_pos⟩
    have h1 := Int.add_lt_add_left (Int.mul_pos hsum_pos hPp_pos) ((concreteStage k n).a * (concreteStage k n).a)
    rw [Int.add_zero] at h1
    exact Int.sub_lt_iff.mpr h1

/-! ### 2. Monotonicity across viewer sieve stages (3 only ≥ 3+5 ≥ 3+5+7 ≥ All) -/

theorem hasDivisorUpTo_mono : ∀ (p d1 d2 : Nat),
    d1 ≤ d2 → hasDivisorUpTo p d1 = true → hasDivisorUpTo p d2 = true
  | _, 0, _, _, h => by cases h
  | _, 1, _, _, h => by cases h
  | _, _ + 2, 0, hle, _ => by omega
  | _, _ + 2, 1, hle, _ => by omega
  | p, d1 + 2, d2 + 2, hle, h => by
    by_cases heq : d1 = d2
    · subst heq; exact h
    · simp only [hasDivisorUpTo, Bool.or_eq_true]
      right
      exact hasDivisorUpTo_mono p (d1 + 2) (d2 + 1) (by omega) h

theorem sievePred_anti {k k' x : Nat} (hk : k ≤ k')
    (h : sievePred k' x = true) : sievePred k x = true := by
  unfold sievePred at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at *
  refine ⟨h.1, ?_⟩
  cases hdiv : hasDivisorUpTo x (Nat.min (2 * k + 3) (x - 1)) with
  | false => rfl
  | true =>
    have hmin_le : Nat.min (2 * k + 3) (x - 1) ≤ Nat.min (2 * k' + 3) (x - 1) :=
      Nat.le_min.mpr
        ⟨Nat.le_trans (Nat.min_le_left _ _) (by omega),
         Nat.min_le_right _ _⟩
    have hdiv' := hasDivisorUpTo_mono x _ _ hmin_le hdiv
    rw [h.2] at hdiv'
    cases hdiv'

theorem count1_mono : ∀ (m : Nat) (P Q : Nat → Bool),
    (∀ x, P x = true → Q x = true) → count1 m P ≤ count1 m Q
  | 0, _, _, _ => Nat.le_refl 0
  | m + 1, P, Q, h => by
    simp only [count1]
    have hrec := count1_mono m P Q h
    cases hP : P (m + 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.le_trans hrec (Nat.le_add_right _ _)
    · have hQ : Q (m + 1) = true := h (m + 1) hP
      rw [hQ]
      simp only [↓reduceIte]
      exact Nat.add_le_add_right hrec 1

theorem stage_monotone {k k' n : Nat} (hk : k ≤ k') :
    (concreteStage k' n).a ≤ (concreteStage k n).a ∧
    (concreteStage k' n).Pp ≤ (concreteStage k n).Pp := by
  unfold concreteStage
  dsimp only
  constructor
  · exact Int.ofNat_le.mpr (count1_mono (n - 1) (sievePred k') (sievePred k)
      (fun x hx => sievePred_anti hk hx))
  · refine Int.ofNat_le.mpr (count1_mono (n - 1) _ _ (fun x hx => ?_))
    simp only [Bool.and_eq_true] at hx ⊢
    exact ⟨sievePred_anti hk hx.1, sievePred_anti hk hx.2⟩

theorem viewer_stages_monotone_chain (n : Nat) (hn : 3 ≤ n) :
    (concreteStage n n).Pp ≤ (concreteStage 2 n).Pp ∧   -- All ≤ 3+5+7
    (concreteStage 2 n).Pp ≤ (concreteStage 1 n).Pp ∧   -- 3+5+7 ≤ 3+5
    (concreteStage 1 n).Pp ≤ (concreteStage 0 n).Pp :=  -- 3+5 ≤ 3 only
  ⟨(stage_monotone (by omega)).2,
   (stage_monotone (by omega)).2,
   (stage_monotone (by omega)).2⟩

/-! ### 3. Final theorem connecting terminal stage k = n to MathDB's GoldbachConjecture -/

theorem hasDivisorUpTo_iff : ∀ (p lim : Nat),
    hasDivisorUpTo p lim = true ↔ ∃ d : Nat, 2 ≤ d ∧ d ≤ lim ∧ d ∣ p
  | _, 0 => Iff.intro (fun h => by cases h)
      (fun ⟨_, hd2, hd0, _⟩ => absurd (Nat.le_trans hd2 hd0) (by decide))
  | _, 1 => Iff.intro (fun h => by cases h)
      (fun ⟨_, hd2, hd1, _⟩ => absurd (Nat.le_trans hd2 hd1) (by decide))
  | p, lim + 2 => by
    simp only [hasDivisorUpTo, Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (hmod | hrec)
      · exact ⟨lim + 2, by omega, by omega, Nat.dvd_of_mod_eq_zero hmod⟩
      · obtain ⟨d, hd2, hdle, hdvd⟩ := (hasDivisorUpTo_iff p (lim + 1)).mp hrec
        exact ⟨d, hd2, by omega, hdvd⟩
    · rintro ⟨d, hd2, hdle, hdvd⟩
      by_cases htop : d = lim + 2
      · subst htop
        exact Or.inl (Nat.mod_eq_zero_of_dvd hdvd)
      · right
        apply (hasDivisorUpTo_iff p (lim + 1)).mpr
        exact ⟨d, hd2, by omega, hdvd⟩

theorem sievePred_n_iff_isPrime (n x : Nat) (hx : x ≤ n) :
    sievePred n x = true ↔ IsPrime x := by
  unfold sievePred IsPrime
  have hmin : Nat.min (2 * n + 3) (x - 1) = x - 1 := Nat.min_eq_right (by omega)
  rw [hmin]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨hx1, hnodiv⟩
    refine ⟨hx1, fun d hdvd => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0; obtain ⟨k, hk⟩ := hdvd; omega
    · by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdx : d = x
        · exact Or.inr hdx
        · exfalso
          have hdle : d ≤ x := Nat.le_of_dvd (by omega) hdvd
          have hex : ∃ d', 2 ≤ d' ∧ d' ≤ x - 1 ∧ d' ∣ x := ⟨d, by omega, by omega, hdvd⟩
          have htrue := (hasDivisorUpTo_iff x (x - 1)).mpr hex
          rw [hnodiv] at htrue
          cases htrue
  · rintro ⟨hx1, hprime⟩
    refine ⟨hx1, ?_⟩
    cases hdiv : hasDivisorUpTo x (x - 1) with
    | false => rfl
    | true =>
      obtain ⟨d, hd2, hdle, hdvd⟩ := (hasDivisorUpTo_iff x (x - 1)).mp hdiv
      rcases hprime d hdvd with rfl | rfl <;> omega

theorem exists_of_pos_count1 : ∀ (m : Nat) (P : Nat → Bool),
    0 < count1 m P → ∃ x : Nat, 1 ≤ x ∧ x ≤ m ∧ P x = true
  | 0, _, h => by cases h
  | m + 1, P, h => by
    simp only [count1] at h
    cases hP : P (m + 1)
    · rw [hP] at h
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨x, hx1, hx2, hxP⟩ := exists_of_pos_count1 m P h
      exact ⟨x, hx1, by omega, hxP⟩
    · exact ⟨m + 1, by omega, by omega, hP⟩

theorem pos_count1_of_exists : ∀ (m : Nat) (P : Nat → Bool),
    (∃ x : Nat, 1 ≤ x ∧ x ≤ m ∧ P x = true) → 0 < count1 m P
  | 0, _, ⟨x, hx1, hx0, _⟩ => by omega
  | m + 1, P, ⟨x, hx1, hxm, hxP⟩ => by
    simp only [count1]
    by_cases htop : x = m + 1
    · subst htop; rw [hxP]; simp only [↓reduceIte]; omega
    · have hrec := pos_count1_of_exists m P ⟨x, hx1, by omega, hxP⟩
      omega

theorem pos_Pp_iff_goldbach_at (n : Nat) (hn : 2 < n) :
    0 < (concreteStage n n).Pp ↔ GoldbachAt n := by
  unfold concreteStage GoldbachAt
  dsimp only
  have hiff :
      (Int.ofNat 0 < Int.ofNat (count1 (n - 1) (fun x => sievePred n x && sievePred n (n - x)))) ↔
      (0 < count1 (n - 1) (fun x => sievePred n x && sievePred n (n - x))) :=
    Int.ofNat_lt
  change Int.ofNat 0 < Int.ofNat (count1 (n - 1) (fun x => sievePred n x && sievePred n (n - x))) ↔ _
  rw [hiff]
  constructor
  · intro hpos
    obtain ⟨x, hx1, hx2, hboth⟩ := exists_of_pos_count1 (n - 1) _ hpos
    simp only [Bool.and_eq_true] at hboth
    have hp : IsPrime x := (sievePred_n_iff_isPrime n x (by omega)).mp hboth.1
    have hq : IsPrime (n - x) := (sievePred_n_iff_isPrime n (n - x) (by omega)).mp hboth.2
    exact ⟨x, n - x, hp, hq, by omega⟩
  · rintro ⟨p, q, hp, hq, hsum⟩
    apply pos_count1_of_exists
    have hp1 : 1 < p := hp.1
    have hq1 : 1 < q := hq.1
    refine ⟨p, by omega, by omega, ?_⟩
    simp only [Bool.and_eq_true]
    have hqn : n - p = q := by omega
    rw [hqn]
    exact ⟨(sievePred_n_iff_isPrime n p (by omega)).mpr hp,
           (sievePred_n_iff_isPrime n q (by omega)).mpr hq⟩

/-! ### 4. Ratio indicators (C₃/Cc and 2Cc/(a+b)) using integer cross-multiplication -/

/-- Extended count of Side-B integers divisible by 3 (b3). -/
def countB3 (k n : Nat) : Nat :=
  let P := sievePred k
  count1 (n - 1) (fun x => !(P x) && (x % 3 == 0))

/-- Ratio represented as a numerator/denominator pair to avoid rationals. -/
structure Ratio where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- Local C₃/Cc ratio: share of multiples of 3 (b3) among Side-B odd integers b for each 2n. -/
def c3OverCcRatio (k n : Nat) : Ratio :=
  let P := sievePred k
  { num := countB3 k n
    den := count1 (n - 1) (fun x => !(P x)) }

/-- Local 2Cc/(a+b) ratio: ordered-pair form Cc / (a + b) (= 2 * Cc_unord / (a + b)). -/
def twoCcOverTpRatio (k n : Nat) : Ratio :=
  let P := sievePred k
  let m := n - 1
  { num := count1 m (fun x => !(P x) && !(P (n - x)))
    den := count1 m P + count1 m (fun x => !(P x)) }

/-- Integer-form predicate expressing that a ratio is at most 1 (100%). -/
def Ratio.leOne (r : Ratio) : Prop := r.num ≤ r.den

/-- 2Cc/(a+b) ≤ 1 always holds (Cc ≤ b ≤ a + b). -/
theorem twoCcOverTpRatio_le_one (k n : Nat) :
    (twoCcOverTpRatio k n).leOne := by
  unfold twoCcOverTpRatio Ratio.leOne
  dsimp only
  have h1 : count1 (n - 1) (fun x => !(sievePred k x) && !(sievePred k (n - x))) ≤
            count1 (n - 1) (fun x => !(sievePred k x)) :=
    count1_mono (n - 1) _ _ (fun x hx => by
      simp only [Bool.and_eq_true] at hx
      exact hx.1)
  exact Nat.le_trans h1 (Nat.le_add_left _ _)

/-- C₃/Cc ≤ 1 always holds (b3 ≤ b). -/
theorem c3OverCcRatio_le_one (k n : Nat) :
    (c3OverCcRatio k n).leOne := by
  unfold c3OverCcRatio countB3 Ratio.leOne
  dsimp only
  exact count1_mono (n - 1) _ _ (fun x hx => by
    simp only [Bool.and_eq_true] at hx
    exact hx.1)

#print axioms twoCcOverTpRatio_le_one
#print axioms c3OverCcRatio_le_one

/-- Main theorem: MathDB's strong Goldbach conjecture (GoldbachConjecture) is
    equivalent to envelope satisfaction at the final stage k = n for all even n > 2. -/
theorem goldbach_iff_all_final_envelopes :
    GoldbachConjecture ↔
      (∀ n : Nat, 2 < n → (2 ∣ n) → Envelope (concreteStage n n)) := by
  constructor
  · intro hGB n hn heven
    have hPos : 0 < (concreteStage n n).Pp :=
      (pos_Pp_iff_goldbach_at n hn).mpr (hGB n hn heven)
    have hEq := equivalence_all_stages n n hn
    have hSumPos : 0 < (concreteStage n n).a + (concreteStage n n).b := by
      unfold concreteStage; dsimp only
      have hab : count1 (n - 1) (sievePred n) + count1 (n - 1) (fun x => !(sievePred n x)) = n - 1 := by
        have hsp := count1_split (n - 1) (fun _ => true) (sievePred n)
        simp only [Bool.true_and] at hsp; rw [← hsp]
        generalize n - 1 = m
        induction m with
        | zero => rfl
        | succ d ih => simp only [count1, ih]; rfl
      change Int.ofNat 0 < Int.ofNat (count1 (n - 1) (sievePred n) + count1 (n - 1) (fun x => !(sievePred n x)))
      rw [hab]
      exact Int.ofNat_lt.mpr (by omega)
    exact hEq.mpr ⟨hSumPos, hPos⟩
  · intro hAllEnv n hn heven
    have hEnv : Envelope (concreteStage n n) := hAllEnv n hn heven
    have ⟨_, hPos⟩ := (equivalence_all_stages n n hn).mp hEnv
    exact (pos_Pp_iff_goldbach_at n hn).mp hPos

#print axioms sync_all_stages
#print axioms equivalence_all_stages
#print axioms stage_monotone
#print axioms viewer_stages_monotone_chain
#print axioms pos_Pp_iff_goldbach_at
#print axioms goldbach_iff_all_final_envelopes

end UniformOneOverPProof


