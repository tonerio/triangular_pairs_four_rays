module

public import Solution

@[expose] public section

namespace TriangularPairs.Signed
open TriangularPairs Arxiv.«2608.27697»

def weak (k : ℤ) (a b : ℕ) :=
  0 < a ∧ 0 < b ∧ ∃ s : ℤ, 0 ≤ s ∧ T a*T b+(-k) = s^2

theorem lift {a b : ℕ} {k : ℤ} (h : weak k a b) : HasTriangularPair (-k) := by
  obtain ⟨ha,hb,s,hs,he⟩ := h
  rcases hs.eq_or_lt with h0|hpos
  · subst s
    let d := 2*a*b+a+b
    have hd : 2*(d:ℤ)+1 = |(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*0| := by
      rw [abs_of_nonneg (by simp; positivity)]
      unfold d
      push_cast
      ring
    have hz : 0 < T a := by
      have h₁ := twoT a
      have hp : 0 < (a:ℤ) := by omega
      linarith [mul_pos hp (show 0 < (a:ℤ)+1 by omega)]
    have hm := mutate he hd
    simp only [mul_zero,sub_zero] at hm
    exact ⟨a,d,_,ha,by unfold d; omega,mul_pos hz (by positivity),hm⟩
  · exact ⟨a,b,s,ha,hb,hpos,he⟩

private theorem least {k : ℤ} (h : HasTriangularPair (-k)) :
    ∃ a b, weak k a b ∧ a ≤ b ∧ ∀ i j, weak k i j → a+b ≤ i+j := by
  classical
  have hex : ∃ r : ℕ, ∃ i j, weak k i j ∧ i+j=r := by
    obtain ⟨i,j,s,hi,hj,hs,hh⟩ := h
    exact ⟨i+j,i,j,⟨hi,hj,s,hs.le,hh⟩,rfl⟩
  obtain ⟨a,b,hab,he⟩ := Nat.find_spec hex
  have low (i j : ℕ) (hw : weak k i j) : a+b ≤ i+j :=
    he.trans_le (Nat.find_min' hex ⟨i,j,hw,rfl⟩)
  rcases le_total a b with hl|hl
  · exact ⟨a,b,hab,hl,low⟩
  · obtain ⟨ha,hb,s,hs,hh⟩ := hab
    exact ⟨b,a,⟨hb,ha,s,hs,by rw [mul_comm]; exact hh⟩,hl,by rw [add_comm]; exact low⟩

/-- Exact reduction to a finite region for EVERY strictly negative integer
shift. No square exclusion, no untested bound on the witnesses. -/
theorem negative {k : ℤ} (hk : 0 < k) :
    HasTriangularPair (-k) ↔ ∃ a b : ℕ, weak k a b ∧ a ≤ b ∧
      (a:ℤ)*((2*(b:ℤ)+1)^2-a-1) ≤ 16*k := by
  refine ⟨?_,fun ⟨_,_,h,_,_⟩ => lift h⟩
  intro h
  obtain ⟨a,b,hw,hab,hmin⟩ := least h
  refine ⟨a,b,hw,hab,?_⟩
  obtain ⟨ha,hb,s,hs,he⟩ := hw
  obtain ⟨d,hd⟩ := fold_odd (2*(a:ℤ)*b+a+b-4*s)
  rw [show 2*(2*(a:ℤ)*b+a+b-4*s)+1=(2*(a:ℤ)+1)*(2*(b:ℤ)+1)-8*s by ring] at hd
  let z := T a*(2*(b:ℤ)+1)-(2*(a:ℤ)+1)*s
  have hz : T a*T d + (-k) = z^2 := mutate he hd
  have hd0 : 0 < d := by
    by_contra! hh
    rw [show d=0 by omega,show T 0=0 by rfl,mul_zero,zero_add] at hz
    linarith [sq_nonneg z]
  have hbd : b ≤ d := Nat.le_of_add_le_add_left
    (hmin a d ⟨ha,hd0,|z|,abs_nonneg _,by rw [sq_abs];exact hz⟩)
  let x := 2*(a:ℤ)+1
  let y := 2*(b:ℤ)+1
  have hx : 3 ≤ x := by unfold x; omega
  have hy : x ≤ y := by unfold x y; omega
  have hm : (8*s)^2 = (x^2-1)*(y^2-1)+64*(-k) := markoff he
  have small : 8*s < x*y := by
    by_contra! hn
    have hx' : 0 < x := by omega
    have hy' : 0 < y := by omega
    nlinarith only [hm,hk,hx,hy,mul_self_le_mul_self (mul_pos hx' hy').le hn,sq_nonneg y]
  change 2*(d:ℤ)+1 = |x*y-8*s| at hd
  rw [abs_of_pos (sub_pos.mpr small)] at hd
  have hbd' : y ≤ 2*(d:ℤ)+1 := by unfold y;omega
  have hl : 8*s ≤ (x-1)*y := by linarith
  have hh := mul_self_le_mul_self (show 0 ≤ 8*s by omega) hl
  unfold x y at hh hm
  linarith only [hm,hh]

/-- Divide by the small index only after proving the factor is positive. -/
theorem finite_negative {k : ℤ} (hk : 0 < k) :
    HasTriangularPair (-k) ↔ ∃ a b : ℕ, weak k a b ∧ a ≤ b ∧ (b:ℤ)*(b+1) ≤ 4*k := by
  refine ⟨?_,fun ⟨_,_,hw,_,_⟩ => lift hw⟩
  intro h
  obtain ⟨a,b,hw,hab,he⟩ := (negative hk).mp h
  have ha : (1:ℤ) ≤ a := by exact_mod_cast hw.1
  have hz : 0 ≤ (2*(b:ℤ)+1)^2-a-2 := by
    have hl : (a:ℤ) ≤ b := by exact_mod_cast hab
    nlinarith [sq_nonneg (b:ℤ)]
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) hz
  have h₂ : 4*((b:ℤ)*(b+1)) ≤ 16*k+1 := by linarith
  exact ⟨a,b,hw,hab,by omega⟩

theorem zero_root_essential :
    HasTriangularPair (-1) ∧ ¬∃ a b, Witness (-1) a b ∧ a ≤ b ∧ (b:ℤ)*(b+1) ≤ 4 := by
  refine ⟨lift (a:=1) (b:=1) (k:=1) ⟨by decide,by decide,0,le_rfl,by decide⟩,?_⟩
  rintro ⟨a,b,⟨ha,_,s,hs,h⟩,hab,hu⟩
  have hb : (b:ℤ) < 2 := by nlinarith
  rw [show a=1 by omega,show b=1 by omega,show T 1=1 by rfl] at h
  nlinarith

theorem positive_square (t : ℕ) (ht : 0 < t) :
    HasTriangularPair ((t:ℤ)^2) := by
  refine ⟨2*t-1,2*t,2*(t:ℤ)^2,by omega,by omega,by positivity,?_⟩
  change T (2*t-1)*T (2*t)+(t:ℤ)^2 = _
  have hu := twoT (2*t-1)
  have hv := twoT (2*t)
  rw [Nat.cast_sub (by omega : 1 ≤ 2*t)] at hu
  push_cast at hu hv
  have h₁ : T (2*t-1) = (t:ℤ)*(2*t-1) := by linarith
  have h₂ : T (2*t) = (t:ℤ)*(2*t+1) := by linarith
  rw [h₁,h₂]
  ring
theorem box (n : ℤ) : HasTriangularPair n ↔
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ b^2 ≤ 4*n.natAbs+1 ∧ ∃ s : ℤ, T a*T b+n = s^2 := by
  constructor
  · intro h
    rcases lt_trichotomy n 0 with hn|hn|hn
    · obtain ⟨a,b,⟨ha,_,s,_,he⟩,hab,hb⟩ :=
        (finite_negative (k := -n) (by omega)).mp (by simpa)
      have hb' : (b:ℤ)^2 ≤ 4*(-n) := by nlinarith
      refine ⟨a,b,ha,hab,?_,s,by simpa using he⟩
      have hh : (b:ℤ)^2 ≤ 4*(n.natAbs:ℤ)+1 := by omega
      exact_mod_cast hh
    · subst n
      exact ⟨1,1,by decide,le_rfl,by decide,1,by decide⟩
    · by_cases sq : ∃ z : ℤ, n = z^2
      · obtain ⟨z,hz⟩ := sq
        have ht : 0 < z.natAbs := by
          by_contra! hf
          have : z = 0 := by omega
          rw [this] at hz
          norm_num at hz
          omega
        have hb : n.natAbs = z.natAbs ^ 2 := by
          apply Int.ofNat_inj.mp
          rw [Int.natAbs_of_nonneg hn.le,hz,Nat.cast_pow,Int.natAbs_sq]
        refine ⟨2*z.natAbs-1,2*z.natAbs,by omega,by omega,?_,2*(z.natAbs:ℤ)^2,?_⟩
        · rw [hb,mul_pow]; omega
        · rw [hz,← Int.natAbs_sq]
          have hu := twoT (2*z.natAbs-1)
          have hv := twoT (2*z.natAbs)
          rw [Nat.cast_sub (by omega : 1 ≤ 2*z.natAbs)] at hu
          simp only [Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hu hv
          rw [show T (2*z.natAbs-1) = (z.natAbs:ℤ)*(2*z.natAbs-1) by linarith,
              show T (2*z.natAbs) = (z.natAbs:ℤ)*(2*z.natAbs+1) by linarith]
          ring
      · obtain ⟨a,b,⟨ha,_,s,_,he⟩,hab,hb⟩ :=
          (fundamental hn (fun z h => sq ⟨z,h⟩)).mp h
        refine ⟨a,b,ha,hab,?_,s,he⟩
        have hh : (b:ℤ)^2 ≤ 4*(n.natAbs:ℤ)+1 := by
          unfold cost at hb
          push_cast at hb
          rw [Int.natAbs_of_nonneg hn.le]
          nlinarith [mul_nonneg (Int.natCast_nonneg a) (sq_nonneg (2*(b:ℤ)+1)),
            mul_nonneg (Int.natCast_nonneg a) (show 0 ≤ (a:ℤ)+1 by omega)]
        exact_mod_cast hh
  · rintro ⟨a,b,ha,hab,_,s,he⟩
    have hw : weak (-n) a b := ⟨ha,by omega, |s|,abs_nonneg _,by rw [neg_neg,sq_abs,he]⟩
    simpa using lift hw

def test (q : ℤ) : Bool := decide (q = (q.toNat.sqrt:ℤ)^2)

theorem detects (q : ℤ) : test q = true ↔ ∃ s : ℤ, q = s^2 := by
  rw [test,decide_eq_true_iff]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨s,rfl⟩
    have h : (s^2).toNat = s.natAbs ^ 2 := by
      apply Int.ofNat_inj.mp
      rw [Int.toNat_of_nonneg (sq_nonneg _),Nat.cast_pow,Int.natAbs_sq]
    rw [h,Nat.sqrt_eq',Int.natAbs_sq]

def check (n : ℤ) : Bool :=
  (List.range ((4*n.natAbs+1).sqrt+1)).any fun b =>
    (List.range (b+1)).any fun a => decide (0 < a) && test (T a*T b+n)

/-- Exact decision procedure, with the zero root converted back to a strictly
positive one. No cap on n or imported search result. -/
theorem check_iff (n : ℤ) : check n = true ↔ HasTriangularPair n := by
  simp only [check,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,Nat.le_sqrt',Bool.and_eq_true,
    decide_eq_true_iff,detects,box]
  constructor
  · rintro ⟨b,hb,a,hab,ha,h⟩
    exact ⟨a,b,ha,hab,hb,h⟩
  · rintro ⟨a,b,ha,hab,hb,h⟩
    exact ⟨b,hb,a,hab,ha,h⟩
theorem signed_examples : HasTriangularPair (-1) ∧ ¬ HasTriangularPair (-23) ∧
    ¬ HasTriangularPair (-33) ∧ ¬ HasTriangularPair (-37) ∧ HasTriangularPair 0 ∧
    HasTriangularPair 1 ∧ ¬ HasTriangularPair 12 ∧ ¬ HasTriangularPair 17 ∧
    ¬ HasTriangularPair 42 := by
  simp only [← check_iff]
  decide +kernel
end TriangularPairs.Signed
