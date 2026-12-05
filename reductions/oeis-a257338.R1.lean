import OMAStatements.S_oeis_a257338
import Mathlib

/-!
# The prime support of labels in the four coprime spiral arms

Source: OEIS A257338 and the registered four-arm model from upstream PR #84885.
Credit: @sturdy4days

The least-choice rule gives a unique infinite sequence. The spiral leaves
each finite set of cells, so every prime power occurs. For labels with
several prime factors, it suffices to establish the following two statements
about the prime divisors of arbitrarily large chosen labels.
-/

namespace OMA.R_oeis_a257338_R1
open OMA.S_oeis_a257338

/-- Arbitrarily large labels are divisible by both 2 and 3. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
    ∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ 6 ∣ a n

/-- Among stages whose labels contain all primes below p, arbitrarily large
labels can be chosen with no earlier neighbor divisible by p. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
    ∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) →
    ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ ∀ q : ℕ, q.Prime → q < p → q ∣ a n) →
    ∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ (∀ q : ℕ, q.Prime → q < p → q ∣ a n) ∧
      ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j

namespace SpiralResearch

open OMA.S_oeis_a257338

/-- Eligibility depends only on labels strictly before the current stage. -/
theorem eligible_congr {a b : ℕ → ℕ} {n v : ℕ} (h : ∀ j < n, a j = b j) :
    Eligible a n v ↔ Eligible b n v := by
  unfold Eligible
  constructor <;> rintro ⟨gt, fresh, cop⟩ <;> refine ⟨gt, ?_, ?_⟩
  · intro j hj
    simpa only [← h j hj] using fresh j hj
  · intro j hj adj
    simpa only [← h j hj] using cop j hj adj
  · intro j hj
    simpa only [h j hj] using fresh j hj
  · intro j hj adj
    simpa only [h j hj] using cop j hj adj

/-- A prime above every preceding positive label is an eligible choice. -/
theorem exists_prime_eligible (a : ℕ → ℕ) (n : ℕ) (ha : ∀ j < n, 0 < a j) :
    ∃ p, Nat.Prime p ∧ Eligible a n p := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes ((Finset.range n).sup a + 1)
  have lt (j : ℕ) (hj : j < n) : a j < p :=
    lt_of_le_of_lt (Finset.le_sup (f := a) (Finset.mem_range.mpr hj)) (by omega)
  exact ⟨p, hp, hp.one_lt, fun j hj => (lt j hj).ne, fun j hj _ =>
    hp.coprime_iff_not_dvd.mpr fun hd => (lt j hj).not_ge (Nat.le_of_dvd (ha j hj) hd)⟩

theorem exists_raw : ∃ a : ℕ → ℕ, (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)) := by
  classical
  let Label := {v : ℕ // 1 < v}
  let pre (n : ℕ) (f : ∀ j, j < n → Label) (j : ℕ) : ℕ :=
    if h : j < n then (f j h).val else 2
  have canExtend (n : ℕ) (f : ∀ j, j < n → Label) : ∃ v, Eligible (pre n f) n v := by
    have hp (j : ℕ) (hj : j < n) : 0 < pre n f j := by
      simpa only [pre, dif_pos hj] using Nat.zero_lt_of_lt (f j hj).property
    obtain ⟨p, _, h⟩ := exists_prime_eligible _ _ hp
    exact ⟨p, h⟩
  let step (n : ℕ) (f : ∀ j, j < n → Label) : Label :=
    if n < 4 then ⟨n + 2, by omega⟩ else
      ⟨Nat.find (canExtend n f), (Nat.find_spec (canExtend n f)).1⟩
  let label (n : ℕ) : Label := Nat.strongRecOn n step
  have eqn (n : ℕ) : label n = step n (fun j _ => label j) := Nat.strongRecOn_eq step n
  let a (n : ℕ) := (label n).val
  have seed (n : ℕ) (h : n < 4) : a n = n + 2 := by
    change (label n).val = n + 2
    rw [eqn, show step n (fun j _ => label j) = ⟨n+2, by omega⟩ from if_pos h]
  refine ⟨a, seed 0 (by decide), seed 1 (by decide), seed 2 (by decide),
    seed 3 (by decide), ?_⟩
  intro n h
  let f (j : ℕ) (_ : j < n) := label j
  have same (j : ℕ) (hj : j < n) : pre n f j = a j := by
    simp only [pre, dif_pos hj, f, a]
  have value : a n = Nat.find (canExtend n f) := by
    change (label n).val = _
    rw [eqn]
    exact congrArg Subtype.val (show step n f =
      ⟨Nat.find (canExtend n f), (Nat.find_spec (canExtend n f)).1⟩ from if_neg (by omega))
  rw [value]
  refine ⟨(eligible_congr same).mp (Nat.find_spec _), ?_⟩
  intro v hv
  exact Nat.find_min' _ ((eligible_congr same).mpr hv)

theorem raw_seed {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) {n : ℕ} (hn : n < 4) : a n = n + 2 := by
  obtain ⟨h0, h1, h2, h3, _⟩ := ha
  interval_cases n <;> simp only [h0, h1, h2, h3]

theorem raw_one_lt {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) (n : ℕ) : 1 < a n := by
  by_cases h : n < 4
  · rw [raw_seed ha h]
    omega
  · exact (ha.2.2.2.2 n (by omega)).1.1

theorem raw_injective {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) : Function.Injective a := by
  have fresh {j n : ℕ} (h : j < n) : a j ≠ a n := by
    by_cases hs : n < 4
    · rw [raw_seed ha (h.trans hs), raw_seed ha hs]
      omega
    · exact (ha.2.2.2.2 n (by omega)).1.2.1 j h
  intro j n heq
  rcases lt_trichotomy j n with hj | he | hn
  · exact ((fresh hj) heq).elim
  · exact he
  · exact ((fresh hn) heq.symm).elim

theorem raw_unique {a b : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))) (hb : (b 0 = 2 ∧ b 1 = 3 ∧ b 2 = 4 ∧ b 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible b n v} (b n))) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 4
    · rw [raw_seed ha hs, raw_seed hb hs]
    · have hn : 4 ≤ n := by omega
      have aa := ha.2.2.2.2 n hn
      have bb := hb.2.2.2.2 n hn
      exact le_antisymm (aa.2 ((eligible_congr ih).mpr bb.1)) (bb.2 ((eligible_congr ih).mp aa.1))

end SpiralResearch
namespace SpiralResearch
open OMA.S_oeis_a257338

/-- The four interleaved arms escape each fixed vertex. During run t each point
lies on the boundary of the square with coordinate interval [-t-1,t]. -/
theorem eventually_not_adjacent (j : ℕ) :
    ∃ B : ℕ, ∀ n≥B, ¬ Adjacent (position j) (position n) := by
  let move (t s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
    match t%4 with
    | 0 => (p.1+s,p.2)
    | 1 => (p.1,p.2-s)
    | 2 => (p.1-s,p.2)
    | _ => (p.1,p.2+s)

  have cases_four (n : ℕ) : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega

  have run (t s : ℕ) (hs : s≤2*t+1) :
      basePosition (t^2+s) = move t s (basePosition (t^2)) := by
    induction s with
    | zero => rcases cases_four t with h|h|h|h <;> simp [move,h]
    | succ s ih =>
      have sq := Nat.sqrt_add_eq' t (show s≤t+t by omega)
      rw [←Nat.add_assoc,basePosition,ih (by omega),sq]
      rcases cases_four t with h|h|h|h <;> simp [h,move] <;> omega


  let corner (t : ℕ) : ℤ × ℤ :=
    match t%4 with
    | 0 => (-(t:ℤ),t)
    | 1 => (t,(t:ℤ)-1)
    | 2 => ((t:ℤ)-1,-(t:ℤ)-1)
    | _ => (-(t:ℤ)-1,-(t:ℤ))

  have base_square (t : ℕ) : basePosition (t^2) = corner t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show (t+1)^2 = t^2+(2*t+1) by ring,run t _ (by omega),ih]
      have step : (t+1)%4 = (t%4+1)%4 := by omega
      rcases cases_four t with h|h|h|h <;> simp [move,corner,step,h] <;> omega


  let OnShell (t : ℕ) (q : ℤ × ℤ) : Prop :=
    -(t:ℤ)-1 ≤ q.1 ∧ q.1 ≤ t ∧ -(t:ℤ)-1 ≤ q.2 ∧ q.2 ≤ t ∧
      (q.1=t ∨ q.1= -(t:ℤ)-1 ∨ q.2=t ∨ q.2= -(t:ℤ)-1)

  have base_shell (k : ℕ) : OnShell k.sqrt (basePosition k) := by
    let t := k.sqrt
    let s := k-t^2
    have lower : t^2≤k := Nat.sqrt_le' _
    have upper : k<(t+1)^2 := Nat.lt_succ_sqrt' _
    have sum : t^2+s=k := Nat.add_sub_of_le lower
    have offset : s≤2*t := by
      rw [show (t+1)^2=t^2+2*t+1 by ring] at upper
      omega
    have val : basePosition k = move t s (corner t) := by
      rw [← sum,run t s (by omega),base_square]
    change OnShell t (basePosition k)
    rw [val]
    rcases cases_four t with h|h|h|h <;> simp [move,corner,h,OnShell] <;> omega

  have position_shell (n : ℕ) : OnShell (n/4).sqrt (position n) := by
    obtain ⟨x,y,hp⟩ : ∃ x y, basePosition (n/4)=(x,y) := ⟨_,_,rfl⟩
    have H := base_shell (n/4)
    rw [hp] at H
    rcases cases_four n with h|h|h|h <;> simp [position,hp,h,OnShell] at H ⊢ <;> omega

  have natAbs_bounds (x : ℤ) : -(x.natAbs:ℤ)≤x ∧ x≤x.natAbs := by
    cases x <;> simp [Int.natAbs]
    omega

  have coord_bounds {q p : ℤ × ℤ} (adj : Adjacent q p) :
      q.1-1 ≤ p.1 ∧ p.1≤q.1+1 ∧ q.2-1≤p.2 ∧ p.2≤q.2+1 := by
    change (q.1-p.1).natAbs+(q.2-p.2).natAbs=1 at adj
    have x := natAbs_bounds (q.1-p.1)
    have y := natAbs_bounds (q.2-p.2)
    omega

  have adjacent_shell_bound {j n : ℕ} (adj : Adjacent (position j) (position n)) :
      (n/4).sqrt ≤ (j/4).sqrt + 1 := by
    have earlier := position_shell j
    have later := position_shell n
    obtain ⟨x₁,x₂,y₁,y₂⟩ := coord_bounds adj
    unfold OnShell at earlier later
    omega


  have adjacent_index_lt {j n : ℕ} (adj : Adjacent (position j) (position n)) :
      n < 4*((j/4).sqrt+2)^2 := by
    have upper := Nat.lt_succ_sqrt' (n/4)
    have l := adjacent_shell_bound adj
    have cmp := Nat.pow_le_pow_left (show (n/4).sqrt+1 ≤ (j/4).sqrt+2 by omega) 2
    have : n/4 < ((j/4).sqrt+2)^2 := lt_of_lt_of_le upper cmp
    omega
  exact ⟨_,fun _ hn ha => (Nat.not_lt_of_ge hn) (adjacent_index_lt ha)⟩

end SpiralResearch
namespace SpiralResearch
open OMA.S_oeis_a257338

/-- An injective sequence of natural numbers eventually escapes any fixed bound. -/
theorem eventually_above_of_injective {a : ℕ → ℕ} (ha : Function.Injective a) (M : ℕ) :
    ∃ B, ∀ n ≥ B, M < a n := by
  have hf : (a ⁻¹' Set.Iic M).Finite := (Set.finite_Iic M).preimage ha.injOn
  obtain ⟨b, hb⟩ := hf.bddAbove
  refine ⟨b + 1, fun n hn => ?_⟩
  by_contra! h
  have hnb : n ≤ b := hb (show n ∈ a ⁻¹' Set.Iic M from h)
  omega

/-- Every positive power of a prime occurs once old vertices eventually cease to be neighbors. -/
theorem raw_hits_prime_power {a : ℕ → ℕ} (ha : (a 0 = 2 ∧ a 1 = 3 ∧ a 2 = 4 ∧ a 3 = 5 ∧
      ∀ n : ℕ, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n)))
    (proper : ∀ j, ∃ B, ∀ n ≥ B, ¬ Adjacent (position j) (position n))
    {p k : ℕ} (hp : p.Prime) (hk : 0 < k) : ∃ n, a n = p ^ k := by
  classical
  by_contra! missing
  obtain ⟨b, large⟩ := eventually_above_of_injective (raw_injective ha) (p ^ k)
  let L := max b 4
  have blocked (n : ℕ) (hn : L ≤ n) :
      ∃ j < n, Adjacent (position j) (position n) ∧ p ∣ a j := by
    by_contra! free
    have eligible : Eligible a n (p ^ k) := by
      refine ⟨one_lt_pow₀ hp.one_lt hk.ne', fun j _ => missing j, fun j hj adj => ?_⟩
      exact (hp.coprime_iff_not_dvd.mpr (free j hj adj)).pow_left k
    have bound := (ha.2.2.2.2 n ((le_max_right b 4).trans hn)).2 eligible
    exact (large n ((le_max_left b 4).trans hn)).not_ge bound
  have late (n : ℕ) (hn : L ≤ n) : ¬ p ∣ a n := by
    obtain ⟨j, hj, adj, hdj⟩ := blocked n hn
    have cop := (ha.2.2.2.2 n ((le_max_right b 4).trans hn)).1.2.2 j hj adj
    intro hdn
    exact hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hdn hdj)
  choose B after using proper
  let n := max L ((Finset.range L).sup B)
  obtain ⟨j, hj, adj, hdj⟩ := blocked n (le_max_left ..)
  have old : j < L := lt_of_not_ge (fun h => late j h hdj)
  have hBn : B j ≤ n := le_trans (Finset.le_sup (f := B) (Finset.mem_range.mpr old)) (le_max_right ..)
  exact after j n hBn adj

end SpiralResearch
namespace SpiralResearch

open OMA.S_oeis_a257338

theorem prime_dvd_primorial_of_le (p B : ℕ) (hp : p.Prime) (hB : p ≤ B) :
    p ∣ primorial B := by
  rw [primorial]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

/-- If a smaller label only involves primes already in the chosen label,
apart from a single prime avoided by the neighbors, then it occurred earlier. -/
theorem covered_by_clear_stage {a : ℕ → ℕ} {p m n : ℕ}
    (least : IsLeast {v : ℕ | Eligible a n v} (a n))
    (hm : 1 < m) (small : m < a n)
    (factors : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p)
    (smaller : ∀ q : ℕ, q.Prime → q < p → q ∣ a n)
    (clear : ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j) :
    ∃ j < n, a j = m := by
  by_contra! missing
  apply (not_lt_of_ge (least.2 (show Eligible a n m from ?_))) small
  refine ⟨hm, missing, ?_⟩
  intro j hj adj
  by_contra bad
  obtain ⟨q, hq, hqm, hqj⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  rcases (factors q hq hqm).lt_or_eq with lt | rfl
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, smaller q hq lt, hqj⟩)
      (least.1.2.2 j hj adj)
  · exact clear j hj adj hqj

/-- An unbounded supply of clear stages supplies actual large labels containing
the new prime. Powers of two enlarge the witness without adding a prime. -/
theorem enlarge_support {a : ℕ → ℕ} {p : ℕ} (large : 2 ≤ p)
    (seed : ∀ i < 4, a i = i + 2)
    (least : ∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (expose : ∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧
      (∀ q : ℕ, q.Prime → q < p → q ∣ a n) ∧
      ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j)
    (R : ℕ) : ∃ i, 4 ≤ i ∧ R < a i ∧ ∀ q : ℕ, q.Prime → q ≤ p → q ∣ a i := by
  let m := 2 ^ (R + 6) * primorial p
  have big : R + 6 < m := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_mul_of_pos_right _ (primorial_pos p))
  obtain ⟨n, late, hn, smaller, clear⟩ := expose m
  have factors (q : ℕ) (hq : q.Prime) (hd : q ∣ m) : q ≤ p := by
    rcases hq.dvd_mul.mp hd with h | h
    · rwa [Nat.prime_eq_prime_of_dvd_pow hq Nat.prime_two h]
    · apply Nat.le_of_mem_primesLE
      rw [← primeFactors_primorial]
      exact Nat.mem_primeFactors.mpr ⟨hq, h, primorial_ne_zero _⟩
  obtain ⟨i, _, eq⟩ := covered_by_clear_stage (least n late) (by omega : 1 < m)
    hn factors smaller clear
  have hi : 4 ≤ i := by
    by_contra! early
    have := seed i early
    omega
  refine ⟨i, hi, by omega, ?_⟩
  intro q hq hle
  rw [eq]
  exact dvd_mul_of_dvd_right (prime_dvd_primorial_of_le q p hq hle) _

theorem prime_support_induction {a : ℕ → ℕ}
    (seed : ∀ i < 4, a i = i + 2)
    (least : ∀ n, 4 ≤ n → IsLeast {v : ℕ | Eligible a n v} (a n))
    (six : ∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ 6 ∣ a n)
    (expose : ∀ p : ℕ, p.Prime → 5 ≤ p →
      (∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ ∀ q : ℕ, q.Prime → q < p → q ∣ a n) →
      ∀ R : ℕ, ∃ n, 4 ≤ n ∧ R < a n ∧ (∀ q : ℕ, q.Prime → q < p → q ∣ a n) ∧
        ∀ j < n, Adjacent (position j) (position n) → ¬p ∣ a j)
    (B R : ℕ) : ∃ n, 4 ≤ n ∧ R < a n ∧ ∀ q : ℕ, q.Prime → q ≤ B → q ∣ a n := by
  induction B generalizing R with
  | zero =>
    obtain ⟨n, hn, big, _⟩ := six R
    exact ⟨n, hn, big, fun q hq hle => False.elim (by have := hq.two_le; omega)⟩
  | succ b ih =>
    by_cases small : b+1 ≤ 4
    · obtain ⟨n, hn, big, sixdvd⟩ := six R
      refine ⟨n, hn, big, ?_⟩
      intro q hq hle
      have h : q ≤ 4 := hle.trans small
      have hd : q ∣ 6 := (by decide : ∀ t : Fin 5, t.val.Prime → t.val ∣ 6) ⟨q, by omega⟩ hq
      exact hd.trans sixdvd
    by_cases prime : (b+1).Prime
    · have prev (M : ℕ) := ih M
      apply enlarge_support (by omega : 2 ≤ b+1) seed least _ R
      apply expose (b+1) prime (by omega)
      intro M
      obtain ⟨n, hn, big, dvd⟩ := prev M
      exact ⟨n, hn, big, fun q hq lt => dvd q hq (by omega)⟩
    · obtain ⟨n, hn, big, dvd⟩ := ih R
      refine ⟨n, hn, big, fun q hq le => dvd q hq ?_⟩
      have : q ≠ b+1 := fun eq => prime (eq ▸ hq)
      omega

/-- An onto sequence supplies arbitrarily large full prime supports on its own. -/
theorem cofinal_support_of_onto {a : ℕ → ℕ} (seed : ∀ i < 4, a i = i+2)
    (onto : ∀ m : ℕ, 1 < m → ∃ j, a j = m) (B R : ℕ) :
    ∃ n, 4 ≤ n ∧ R < a n ∧ ∀ q : ℕ, q.Prime → q ≤ B → q ∣ a n := by
  let m := (R+7) * primorial B
  have big : R+7 ≤ m := Nat.le_mul_of_pos_right _ (primorial_pos B)
  obtain ⟨n, hn⟩ := onto m (by omega)
  have late : 4 ≤ n := by
    by_contra! early
    have := seed n early
    omega
  refine ⟨n, late, by omega, ?_⟩
  intro q hq hB
  rw [hn]
  exact dvd_mul_of_dvd_right (prime_dvd_primorial_of_le q B hq hB) _

end SpiralResearch
open SpiralResearch

/-- The two residuals also follow from the registered conclusion. Uniqueness
identifies every sequence satisfying the local rule with the onto sequence. -/
theorem necessary : (type_of% @OMA.S_oeis_a257338.main) → H1 ∧ H2 := by
  rintro ⟨b, h0, h1, h2, h3, least, onto⟩
  have hb := And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3 least)))
  constructor
  · intro a ha R
    have eq := raw_unique ha hb
    subst a
    obtain ⟨n, heq⟩ := onto (6*(R+7)) (by omega)
    have late : 4 ≤ n := by
      by_contra! early
      have := raw_seed hb early
      omega
    exact ⟨n, late, by omega, heq ▸ dvd_mul_right 6 (R+7)⟩
  · intro a ha p hp _ _ R
    have eq := raw_unique ha hb
    subst a
    obtain ⟨n, hn, big, all⟩ := cofinal_support_of_onto (fun _ h => raw_seed hb h) onto p R
    refine ⟨n, hn, big, fun q hq hlt => all q hq hlt.le, ?_⟩
    intro j hj adj hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, all p hp le_rfl, hd⟩)
      ((least n hn).1.2.2 j hj adj)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257338.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := exists_raw
  refine ⟨a, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, ?_⟩
  intro m hm
  by_cases power : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p^k = m
  · obtain ⟨p, k, hp, hk, rfl⟩ := power
    exact raw_hits_prime_power ha eventually_not_adjacent hp hk
  · obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
    obtain ⟨n, hn, big, all⟩ := prime_support_induction
      (fun _ h => raw_seed ha h) ha.2.2.2.2 (h1 a ha) (h2 a ha) p m
    have least := ha.2.2.2.2 n hn
    have clear (j : ℕ) (hj : j < n) (adj : Adjacent (position j) (position n)) : ¬p ∣ a j := by
      intro hd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, all p hp le_rfl, hd⟩)
        (least.1.2.2 j hj adj)
    obtain ⟨j, _, eq⟩ := covered_by_clear_stage least hm big
      (fun q _ hd => (Nat.le_of_dvd (by omega : 0 < m) hd).trans hmp)
      (fun q hq lt => all q hq lt.le) clear
    exact ⟨j, eq⟩

end OMA.R_oeis_a257338_R1
