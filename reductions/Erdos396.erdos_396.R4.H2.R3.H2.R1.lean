import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3

/-! Positive upper density of blocks passing a single-carry test suffices.
For prime squares above a cutoff the exceptional proportion is at most the
window length divided by the cutoff. Below it, a single maximal digit in
a suitable prime-power base supplies all the remaining carries. -/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1

open Finset
open scoped Classical

/-- Positive upper density of length-L blocks in which every relevant prime
divisor gives at least one doubling carry in its cofactor. -/
def H1 : Prop := ∃ B : ℕ, ∀ L : ℕ, ∃ C : ℕ, ∀ M : ℕ, ∃ N ≥ M, ∃ S : Finset ℕ,
    N < C * S.card ∧ ∀ n ∈ S, L ≤ n ∧ n < N ∧ ∀ i < L,
      ∀ p : ℕ, p.Prime → B < p → p ∣ n-i →
        ∃ t : ℕ, p^t ≤ 2 * (((n-i)/p) % p^t)

/-- In any fixed finite collection of bases, almost every integer contains
the maximal digit in each base. D is the reciprocal error tolerance. -/
def H2 : Prop := ∀ Q D : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∃ E : Finset ℕ,
    D * E.card ≤ N ∧ ∀ m < N, m ∉ E → ∀ q : ℕ, 2 ≤ q → q ≤ Q →
      ∃ j : ℕ, m / q^j % q = q-1

/- The digit count adapts the fixed-base argument of
Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H3.R1. -/
theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

/-- Counting integers whose first k digits all avoid the largest digit.
The induction removes the units digit. -/
theorem omitted_digit_count {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) :
    ((range (d*q^k)).filter (fun n => ∀ i < k, n / q^i % q ≠ q-1)).card ≤ d*(q-1)^k := by
  let Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1
  change ((range (d*q^k)).filter (Omits q k)).card ≤ d*(q-1)^k
  induction k with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

/-- The omission estimate on complete digit blocks implies density zero on
arbitrary initial intervals. Round the interval up to a full block. -/
theorem maximal_digit_in_one_base {q : ℕ} (hq : 2 ≤ q) (C : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ E : Finset ℕ, C*E.card ≤ N ∧
      ∀ n < N, n ∉ E → ∃ i : ℕ, n / q^i % q = q-1 := by
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) =
        (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  let E := (range (d*q^j)).filter (fun n => ∀ i < j, n / q^i % q ≠ q-1)
  refine ⟨E, ?_, ?_⟩
  · have twice := Nat.mul_le_mul_left (2*C) (omitted_digit_count hq j d)
    have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
      simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
    have dd : d*q^j ≤ N+q^j := by
      dsimp [d]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
    have tot := twice.trans (scale.trans dd)
    rw [Nat.mul_assoc] at tot
    exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

  · intro n hn outside
    by_contra! absent
    exact outside (mem_filter.mpr ⟨mem_range.mpr (hn.trans lim), fun i _ => absent i⟩)

/-- A finite union of the single-base omission sets still has density zero. -/
theorem maximal_digits_in_finite_bases : H2 := by
  intro Q
  induction Q with
  | zero =>
    intro D
    exact ⟨0, fun N _ => ⟨∅, by simp, by intros; omega⟩⟩
  | succ Q ih =>
    intro D
    by_cases hq : 2 ≤ Q+1
    · obtain ⟨M, old⟩ := ih (2*D)
      obtain ⟨K, last⟩ := maximal_digit_in_one_base hq (2*D)
      refine ⟨max M K, fun N hN => ?_⟩
      obtain ⟨E, countE, goodE⟩ := old N ((le_max_left ..).trans hN)
      obtain ⟨F, countF, goodF⟩ := last N ((le_max_right ..).trans hN)
      refine ⟨E ∪ F, ?_, ?_⟩
      · have count := Nat.mul_le_mul_left D (card_union_le E F)
        rw [Nat.mul_add] at count
        rw [Nat.mul_assoc] at countE countF
        omega
      · intro n hn clear q hq' hle
        by_cases eq : q = Q+1
        · subst q
          exact goodF n hn (fun h => clear (mem_union_right _ h))
        · exact goodE n hn (fun h => clear (mem_union_left _ h)) q hq' (by omega)
    · exact ⟨0, fun N _ => ⟨∅, by simp, by intros; omega⟩⟩

/-- A carry in the cofactor moves up one position when multiplied by p. -/
theorem cofactor_carry {m p t : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hc : p^t ≤ 2 * ((m/p) % p^t)) : 1 ≤ m.centralBinom.factorization p := by
  have carry : p^(t+1) ≤ 2 * (m % p^(t+1)) := by
    obtain ⟨u,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp.pos] at hc
    rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left p hc
  let b := Nat.log p (m+m) + t + 2
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp
    (show Nat.log p (m+m) < b by dsimp [b]; omega)]
  apply card_pos.mpr
  exact ⟨t+1, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩,
    by simpa only [two_mul] using carry⟩⟩

/- The maximal-digit Kummer argument follows the one in
Erdos396.erdos_396.R1.H2.R1.H2.R2. -/
/-- Reducing one less than a multiple gives the largest available residue. -/
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

/- The square-divisor sieve for backward windows is from
Erdos396.erdos_396.R1.H2.R1.H2.R3. Its base p may be composite. -/
/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega


/-- Outside the square sieve, a repeated prime is small and its valuation
is below twice the cutoff, since a larger valuation produces a composite square. -/
theorem repeated_prime_bounds {T m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (noSquare : ∀ q : ℕ, T < q → ¬ q^2 ∣ m) (repeated : 2 ≤ m.factorization p) :
    p ≤ T ∧ m.factorization p < 2*T := by
  constructor
  · by_contra! h
    exact noSquare p h ((hp.pow_dvd_iff_le_factorization hm).mpr repeated)
  · by_contra! h
    have large : T < p^T :=
      (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le T)
    apply noSquare (p^T) large
    rw [← pow_mul, Nat.mul_comm]
    exact (hp.pow_dvd_iff_le_factorization hm).mpr h

/-- Each exceptional integer spoils at most L backward window endpoints. -/
theorem shift_cover (E : Finset ℕ) (L : ℕ) : ∃ F : Finset ℕ,
    F.card ≤ L*E.card ∧ ∀ n i : ℕ, i < L → i ≤ n → n-i ∈ E → n ∈ F := by
  let shifts := fun i : ℕ => E.image (fun m => m+i)
  refine ⟨(range L).biUnion shifts, ?_, ?_⟩
  · simpa using (card_biUnion_le_card_mul (range L) shifts E.card (fun _ _ => card_image_le))
  · intro n i hi hin hm
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨n-i,hm,Nat.sub_add_cancel hin⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R3.H2 := by
  rintro ⟨B, blocks⟩ digits
  refine ⟨B, fun L => ?_⟩
  obtain ⟨C, many⟩ := blocks L
  let T := 2*C*L+1
  let r := 2*T
  have hT : 0 < T := by dsimp [T]; omega
  obtain ⟨M, sparse⟩ := digits (T^r) (2*C*L)
  obtain ⟨N, hN, S, size, good⟩ := many M
  obtain ⟨E, countE, hasDigit⟩ := sparse N hN
  obtain ⟨F, countF, hitF⟩ := shift_cover E L
  obtain ⟨G, countG, hitG⟩ := square_cover N T L hT
  have boundF : 2*C*F.card ≤ N := by
    exact (Nat.mul_le_mul_left (2*C) countF).trans (by simpa only [Nat.mul_assoc] using countE)
  have boundG : 2*C*G.card ≤ N := by
    calc
      _ ≤ 2*C*(L*(N/T)) := Nat.mul_le_mul_left _ countG
      _ ≤ T*(N/T) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp [T]; omega)
      _ ≤ N := Nat.mul_div_le N T
  have both := Nat.mul_le_mul_left C (card_union_le F G)
  rw [Nat.mul_add] at both
  have outside : ¬ S ⊆ F ∪ G := by
    intro sub
    have := (Nat.mul_le_mul_left C (card_le_card sub)).trans both
    rw [Nat.mul_assoc] at boundF boundG
    omega
  obtain ⟨n, hn, clean⟩ := Finset.not_subset.mp outside
  obtain ⟨hnL, hnN, oneCarry⟩ := good n hn
  refine ⟨n-L, ?_⟩
  intro j hj p hp hB
  let i := L-(j+1)
  have hi : i < L := by dsimp [i]; omega
  have eqn : n-L+j+1 = n-i := by dsimp [i]; omega
  rw [eqn]
  by_cases hd : p ∣ n-i
  · by_cases high : 2 ≤ (n-i).factorization p
    · have noSquare (q : ℕ) (hq : T < q) (h : q^2 ∣ n-i) : False :=
        clean (mem_union_right _ (hitG n hnN hnL i hi q hq h))
      obtain ⟨hpT, hv⟩ := repeated_prime_bounds hp (by omega : n-i ≠ 0) noSquare high
      have notE : n-i ∉ E := fun h => clean (mem_union_left _ (hitF n i hi (by omega) h))
      have base : 2 ≤ p^r :=
        hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ r by dsimp [r]; omega))
      obtain ⟨k, hk⟩ := hasDigit (n-i) (by omega) notE (p^r) base (Nat.pow_le_pow_left hpT r)
      exact hv.le.trans (maximal_block hp hk)
    · obtain ⟨t, ht⟩ := oneCarry i hi p hp hB hd
      exact (show (n-i).factorization p ≤ 1 by omega).trans (cofactor_carry hp hd ht)
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1
