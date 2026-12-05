import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1
import Mathlib

/-!
A moving prime cutoff for the eighteen consecutive factors of Erdos 396.
Credit: @physbuzz. Pomerance's governor-set comparison and Ford–Konyagin,
Divisibility of the central binomial coefficient, Proposition 1, motivate
the lower range. Their estimate concerns a single unshifted integer.
The H1 here measures the full eighteen-term demand at a power cutoff.
On the upper side H2 asks for only one carry per distinct prime. The
telescoping square count proves that higher multiplicities there can be
discarded at an explicit cost. This complements @kaleidoKurt's two-window
approach and @CataP97's checked result for a fixed finite prime set.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
open Finset

/-- Below a growing power cutoff, valuation failures occupy a vanishing
proportion as the reciprocal exponent increases. -/
def H1 : Prop := by
  classical
  exact ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ L : ℕ, ∀ N ≥ L,
    (2*d) * ((range N).filter (fun n => 18 ≤ n ∧
      ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
        n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card ≤ N

/-- At arbitrarily small positive cutoff exponents 1/d, more than one
endpoint in d supplies at least one carry for each prime factor above
the cutoff. One carry per prime is the only test here. -/
def H2 : Prop := by
  classical
  exact ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ L : ℕ, ∃ N ≥ L,
    N < d * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p^d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)).card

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

theorem divisor_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (h : p ∣ n.descFactorial w) :
    ∃ i < w, p ∣ n-i := by
  induction w with
  | zero => exact (hp.not_dvd_one (by simpa using h)).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with last|prev
    · exact ⟨w,by omega,last⟩
    · obtain ⟨i,hi,hd⟩:=ih prev
      exact ⟨i,by omega,hd⟩

/-- A prime larger than the window cannot divide two separate terms. A square
required by the product is therefore required by one of its terms. -/
theorem square_offset {p n : ℕ} (hp : p.Prime) (w : ℕ) (hn : w ≤ n) (hw : w < p)
    (div : p^2 ∣ n.descFactorial w) : ∃ i < w, p^2 ∣ n-i := by
  induction w with
  | zero =>
    have bad : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa using div)
    exact (hp.not_dvd_one bad).elim
  | succ w ih =>
    rw [Nat.descFactorial_succ] at div
    by_cases h : p ∣ n-w
    · have other : ¬p ∣ n.descFactorial w := by
        intro hd
        obtain ⟨i,hi,hit⟩:=divisor_offset hp w hd
        have hsum : p ∣ (n-w)+(w-i) := by rwa [show n-w+(w-i)=n-i by omega]
        have dd:=(Nat.dvd_add_right h).mp hsum
        have := Nat.le_of_dvd (show 0 < w-i by omega) dd
        omega
      exact ⟨w,by omega,((hp.coprime_iff_not_dvd.mpr other).pow_left 2).dvd_of_dvd_mul_right div⟩
    · obtain ⟨i,hi,hit⟩:=ih (by omega) (by omega)
        (((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left div)
      exact ⟨i,by omega,hit⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1.H2 := by
  classical
  rintro ⟨d₀,small⟩ big
  obtain ⟨d,hd,many⟩:=big (max d₀ 1)
  have dp : 0 < d := by omega
  obtain ⟨L,thin⟩:=small d (by omega)
  let T:=36*d
  obtain ⟨N,hN,thick⟩:=many (max L (T^d))
  have slim:=thin N (by omega)
  let B:=(range N).filter (fun n => 18 ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p^d ≤ N ∧
        n.centralBinom.factorization p < (n.descFactorial 18).factorization p)
  let G:=(range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p^d → p ∣ n.descFactorial 18 → p ∣ n.centralBinom)
  change (2*d)*B.card ≤ N at slim
  change N < d*G.card at thick
  obtain ⟨E,cap,exc⟩:=square_cover N T 18 (by dsimp [T];omega)
  have squareBudget : (2*d)*E.card ≤ N := calc
    _ ≤ (2*d)*(18*(N/T)) := Nat.mul_le_mul_left _ cap
    _ = N/T*T := by dsimp [T];ring
    _ ≤ N := Nat.div_mul_le_self .. 
  by_contra none
  change ¬∃ n : ℕ, n.descFactorial 18 ∣ n.centralBinom at none
  have covered : G ⊆ B ∪ E := by
    intro n h
    obtain ⟨hn,h18,large⟩:=mem_filter.mp h
    have hNn:=mem_range.mp hn
    have nz : n.descFactorial 18 ≠ 0 := (Nat.descFactorial_pos.mpr h18).ne'
    have cz:= (Nat.centralBinom_pos n).ne'
    have bad : ¬ (n.descFactorial 18).factorization ≤ n.centralBinom.factorization :=
      fun le => none ⟨n,(Nat.factorization_le_iff_dvd nz cz).mp le⟩
    have ex : ∃ p, n.centralBinom.factorization p < (n.descFactorial 18).factorization p := by
      by_contra! all
      exact bad all
    obtain ⟨p,hp⟩:=ex
    have pos : 0 < (n.descFactorial 18).factorization p := by omega
    have prime : p.Prime := by
      by_contra notPrime
      exact pos.ne' (Nat.factorization_eq_zero_of_not_prime _ notPrime)
    by_cases cut : p^d ≤ N
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h18,p,prime,cut,hp⟩)
    have above : T < p := by
      by_contra! le
      have power:=Nat.pow_le_pow_left le d
      omega
    have supply:=prime.factorization_pos_of_dvd cz (large p prime (by omega) (Nat.dvd_of_factorization_pos pos.ne'))
    have sq := (prime.pow_dvd_iff_le_factorization nz).mpr (show 2 ≤ (n.descFactorial 18).factorization p by omega)
    obtain ⟨i,hi,dv⟩:=square_offset prime 18 h18 (by dsimp [T] at above;omega) sq
    exact mem_union_right _ (exc n hNn h18 i hi p above dv)
  have cards:=(card_le_card covered).trans (card_union_le ..)
  have total:=Nat.mul_le_mul_left (2*d) cards
  rw [Nat.mul_add] at total
  simp only [Nat.mul_assoc] at total slim squareBudget
  omega

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
