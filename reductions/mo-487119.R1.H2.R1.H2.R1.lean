import OMAReductions.R_mo_487119_R1_H2_R1
import Mathlib

/-! Hard-core reduction of mo-487119.R1.H2.R1.H2 (finalB k = k forces k prime, k odd, k ≠ 1).
H1 and H2 are the remaining hard cases; main proves every other case. No waiver of the reduction
guard applies (an earlier header wrongly claimed one).
The orbit is d_0 = 1, d_(i+1) = d_i + 1 + gcd(d_i, n), written inline as an iterate.

main proves, for odd composite k: 3 ∣ k (T3.three_dvd); k % 3 = 2 (mod3_two); 5 ∣ k (F5.five_dvd);
prime powers (PP.prime_power_fails with reform); and for k % 3 = 1 with a prime factor 2 mod 3:
least prime factor 2 mod 3 (GA.s1_minfac), a static witness D (GA.gb_static_fails: D odd, D < k,
gcd(D, k) % 3 = 2 and D % (2G) ≤ G for every divisor G % 3 = 1 of k), and the step from one orbit
value below k with gcd 2 mod 3 to finalB k ≠ k (GA.s1_step1).

H1 is the remaining hard case gap (b): k % 3 = 1, 5 ∤ k, least prime factor 1 mod 3, some prime
factor 2 mod 3, no static witness. It asks only for an orbit value below k whose gcd with k is
2 mod 3. Tested: every k < 3*10^8 in the class k % 3 = 1 with a prime factor 2 mod 3 has such a
value (direct orbit scan); the first k without a static witness is 3497767 = 7^2*13*17^2*19, and
there are 16 below 2*10^7.
H2 is the remaining hard case Step 2: odd composite k, not a prime power, every prime factor
1 mod 3. Tested: all 8729393 odd composites below 2*10^7 have finalB k ≠ k.
No helper definitions: each auxiliary function is Classical.choose of an existence theorem. -/
namespace OMA.R_mo_487119_R1_H2_R1_H2_R1
open OMA.S_mo_487119

theorem dseq_ex : ∃ d : ℕ → ℕ → ℕ, ∀ n, d n 0 = 1 ∧ ∀ j, d n (j + 1) = d n j + 1 + Nat.gcd (d n j) n :=
  ⟨fun n i => (fun d => d + 1 + Nat.gcd d n)^[i] 1,
   fun n => ⟨rfl, fun j => by simp only [Function.iterate_succ_apply']⟩⟩

theorem dseq_zero (n : ℕ) : Classical.choose dseq_ex n 0 = 1 := (Classical.choose_spec dseq_ex n).1

theorem dseq_succ (n j : ℕ) : Classical.choose dseq_ex n (j + 1) =
    Classical.choose dseq_ex n j + 1 + Nat.gcd (Classical.choose dseq_ex n j) n :=
  (Classical.choose_spec dseq_ex n).2 j

theorem dseq_iter (n i : ℕ) : Classical.choose dseq_ex n i = (fun d => d + 1 + Nat.gcd d n)^[i] 1 := by
  induction i with
  | zero => rw [dseq_zero]; rfl
  | succ k ih => rw [dseq_succ, ih, Function.iterate_succ_apply']

theorem f_ex : ∃ f : ℕ → ℕ × ℕ → ℕ → ℕ × ℕ, ∀ n, f n = fun s j =>
    let i := j + 1
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + i), s.2 + Nat.gcd (s.1 + n - i) (s.2 + i - 1)) :=
  ⟨_, fun _ => rfl⟩

theorem f_def (n : ℕ) (s : ℕ × ℕ) (j : ℕ) : Classical.choose f_ex n s j =
    (s.1 + Nat.gcd (s.1 + s.2) (s.1 - n + (j + 1)),
     s.2 + Nat.gcd (s.1 + n - (j + 1)) (s.2 + (j + 1) - 1)) := by
  rw [Classical.choose_spec f_ex n]

theorem fold_ex : ∃ g : ℕ → ℕ → ℕ × ℕ, ∀ n j,
    g n j = (List.range j).foldl (Classical.choose f_ex n) (n, 1) := ⟨_, fun _ _ => rfl⟩

theorem fold_def (n j : ℕ) : Classical.choose fold_ex n j =
    (List.range j).foldl (Classical.choose f_ex n) (n, 1) := Classical.choose_spec fold_ex n j

theorem finalB_eq (n : ℕ) : finalB n = (Classical.choose fold_ex n (n - 1)).2 := by
  rw [fold_def, Classical.choose_spec f_ex n]; rfl

theorem pot_w_ex : ∃ w : ℕ → ℕ → ℕ, ∀ p d,
    w p d = if d % (2 * p) ≤ p then (p - d % (2 * p)) / 2 else (3 * p - d % (2 * p)) / 2 :=
  ⟨_, fun _ _ => rfl⟩

theorem pot_w_def (p d : ℕ) : Classical.choose pot_w_ex p d =
    if d % (2 * p) ≤ p then (p - d % (2 * p)) / 2 else (3 * p - d % (2 * p)) / 2 :=
  Classical.choose_spec pot_w_ex p d

theorem pot_psi_ex : ∃ ψ : ℕ → ℕ → ℕ → ℤ, ∀ n p j, ψ n p j =
    (Classical.choose dseq_ex n j : ℤ) - 3 * (j : ℤ)
      - (Classical.choose pot_w_ex p (Classical.choose dseq_ex n j) : ℤ) := ⟨_, fun _ _ _ => rfl⟩

theorem pot_psi_def (n p j : ℕ) : Classical.choose pot_psi_ex n p j =
    (Classical.choose dseq_ex n j : ℤ) - 3 * (j : ℤ)
      - (Classical.choose pot_w_ex p (Classical.choose dseq_ex n j) : ℤ) :=
  Classical.choose_spec pot_psi_ex n p j

theorem s1_N2_ex : ∃ N : ℕ → ℕ → ℕ, ∀ n, N n 0 = 0 ∧ ∀ j, N n (j + 1) =
    N n j + (if Nat.gcd (Classical.choose dseq_ex n j) n % 3 = 2 then 1 else 0) :=
  ⟨fun n j => Nat.rec 0
      (fun i acc => acc + (if Nat.gcd (Classical.choose dseq_ex n i) n % 3 = 2 then 1 else 0)) j,
   fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem s1_N2_zero (n : ℕ) : Classical.choose s1_N2_ex n 0 = 0 := (Classical.choose_spec s1_N2_ex n).1

theorem s1_N2_succ (n j : ℕ) : Classical.choose s1_N2_ex n (j + 1) = Classical.choose s1_N2_ex n j +
    (if Nat.gcd (Classical.choose dseq_ex n j) n % 3 = 2 then 1 else 0) :=
  (Classical.choose_spec s1_N2_ex n).2 j

theorem fold_succ (n j : ℕ) : (Classical.choose fold_ex) n (j + 1) = (Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j := by
  simp [fold_def, List.range_succ, List.foldl_append]

theorem snd_ge (n : ℕ) (hn : 1 ≤ n) : ∀ j ≤ n - 1, j + 1 ≤ ((Classical.choose fold_ex) n j).2 := by
  intro j hj
  induction j with
  | zero =>
    simp [fold_def]
  | succ j ih =>
    rw [fold_succ]
    have ihv := ih (by omega)
    have hpos : 0 < Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) :=
      Nat.gcd_pos_of_pos_right _ (by
        have : 1 ≤ ((Classical.choose fold_ex) n j).2 := by omega
        omega)
    have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).2 =
        ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    omega

theorem snd_eq (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, ((Classical.choose fold_ex) n j).2 = j + 1 := by
  have hge := snd_ge n hn
  have key : ∀ t ≤ n - 1, ((Classical.choose fold_ex) n ((n - 1) - t)).2 = (n - 1) - t + 1 := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.sub_zero]
      omega
    | succ t ih =>
      set m := (n - 1) - (t + 1)
      have hm : m + 1 = (n - 1) - t := by omega
      have ihv := ih (by omega)
      rw [← hm] at ihv
      rw [fold_succ] at ihv
      have hpos : 0 < Nat.gcd (((Classical.choose fold_ex) n m).1 + n - (m + 1)) (((Classical.choose fold_ex) n m).2 + (m + 1) - 1) :=
        Nat.gcd_pos_of_pos_right _ (by
          have : 1 ≤ ((Classical.choose fold_ex) n m).2 := by
            have := hge m (by omega)
            omega
          omega)
      have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n m) m).2 =
          ((Classical.choose fold_ex) n m).2 +
            Nat.gcd (((Classical.choose fold_ex) n m).1 + n - (m + 1)) (((Classical.choose fold_ex) n m).2 + (m + 1) - 1) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      have hgm := hge m (by omega)
      have hgoal : ((Classical.choose fold_ex) n m).2 = m + 1 := by omega
      exact hgoal
  intro j hj
  have ht : (n - 1) - ((n - 1) - j) = j := by omega
  have hv := key ((n - 1) - j) (by omega)
  rw [ht] at hv
  exact hv

theorem inc_one (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j < n - 1,
      Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) = 1 := by
  intro j hj
  have h0 := snd_eq n hn hend j (by omega)
  have h1 := snd_eq n hn hend (j + 1) (by omega)
  rw [fold_succ] at h1
  have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).2 =
      ((Classical.choose fold_ex) n j).2 + Nat.gcd (((Classical.choose fold_ex) n j).1 + n - (j + 1)) (((Classical.choose fold_ex) n j).2 + (j + 1) - 1) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  omega

theorem dseq_ge (n : ℕ) : ∀ j, 2 * j + 1 ≤ (Classical.choose dseq_ex) n j := by
  intro j
  induction j with
  | zero => simp [dseq_zero, dseq_succ]
  | succ j ih =>
    have hpos : 0 < Nat.gcd ((Classical.choose dseq_ex) n j) n := Nat.gcd_pos_of_pos_left _ (by omega)
    have he : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    omega

theorem fst_inv (n : ℕ) (hn : 1 ≤ n) (hend : ((Classical.choose fold_ex) n (n - 1)).2 = n) :
    ∀ j ≤ n - 1, ((Classical.choose fold_ex) n j).1 + (j + 1) = n + (Classical.choose dseq_ex) n j := by
  intro j hj
  induction j with
  | zero => simp [fold_def, dseq_zero, dseq_succ]
  | succ j ih =>
    have ihv := ih (by omega)
    have hB := snd_eq n hn hend j (by omega)
    have hd := dseq_ge n j
    rw [fold_succ]
    have he : ((Classical.choose f_ex) n ((Classical.choose fold_ex) n j) j).1 =
        ((Classical.choose fold_ex) n j).1 + Nat.gcd (((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2) (((Classical.choose fold_ex) n j).1 - n + (j + 1)) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    have h1 : ((Classical.choose fold_ex) n j).1 + ((Classical.choose fold_ex) n j).2 = n + (Classical.choose dseq_ex) n j := by omega
    have h2 : ((Classical.choose fold_ex) n j).1 - n + (j + 1) = (Classical.choose dseq_ex) n j := by omega
    rw [h1, h2] at he
    have hg : Nat.gcd (n + (Classical.choose dseq_ex) n j) ((Classical.choose dseq_ex) n j) = Nat.gcd ((Classical.choose dseq_ex) n j) n := by
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [hg] at he
    omega

/-- GOAL 1 -/
theorem reform (n : ℕ) (hn : 1 ≤ n) (h : finalB n = n) :
    ∀ j < n - 1, Nat.gcd (2 * n + (Classical.choose dseq_ex) n j - 1) (2 * j + 1) = 1 := by
  intro j hj
  have hend : ((Classical.choose fold_ex) n (n - 1)).2 = n := by rw [← finalB_eq]; exact h
  have hg := inc_one n hn hend j hj
  have hB := snd_eq n hn hend j (by omega)
  have hA := fst_inv n hn hend j (by omega)
  have hd := dseq_ge n j
  rw [hB] at hg
  have e1 : ((Classical.choose fold_ex) n j).1 + n - (j + 1) = 2 * n + (Classical.choose dseq_ex) n j - 2 * (j + 1) := by omega
  have e2 : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
  rw [e1, e2] at hg
  have e3 : 2 * n + (Classical.choose dseq_ex) n j - 1 = (2 * n + (Classical.choose dseq_ex) n j - 2 * (j + 1)) + (2 * j + 1) := by omega
  rw [e3, Nat.gcd_add_self_left]
  exact hg

namespace GA

theorem dseq_odd (n : ℕ) (hodd : n % 2 = 1) : ∀ j, (Classical.choose dseq_ex) n j % 2 = 1 := by
  intro j
  induction j with
  | zero => simp [dseq_zero, dseq_succ]
  | succ j ih =>
    have he : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    have hg : Nat.gcd ((Classical.choose dseq_ex) n j) n % 2 = 1 := by
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_right ((Classical.choose dseq_ex) n j) n
      rcases Nat.even_or_odd (Nat.gcd ((Classical.choose dseq_ex) n j) n) with ⟨a, ha⟩ | ⟨a, ha⟩
      · exfalso
        rw [ha] at hc
        have : n = 2 * (a * c) := by rw [hc]; ring
        omega
      · omega
    omega

theorem step_le (n : ℕ) (hodd : n % 2 = 1) (j : ℕ) (hlt : (Classical.choose dseq_ex) n j < n) :
    (Classical.choose dseq_ex) n (j + 1) ≤ n := by
  have he : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  have hd := dseq_odd n hodd j
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.gcd ((Classical.choose dseq_ex) n j) n := ⟨_, rfl⟩
  rw [← hg] at he
  have hgo : g % 2 = 1 := by
    obtain ⟨c, hc⟩ : g ∣ n := by rw [hg]; exact Nat.gcd_dvd_right _ _
    rcases Nat.even_or_odd g with ⟨a, ha⟩ | ⟨a, ha⟩
    · exfalso
      rw [ha] at hc
      have : n = 2 * (a * c) := by rw [hc]; ring
      omega
    · omega
  have hgd : g ∣ n - (Classical.choose dseq_ex) n j := by
    rw [hg]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  have h2d : 2 ∣ n - (Classical.choose dseq_ex) n j := by omega
  have hcop : Nat.Coprime 2 g := by
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm]
    rw [Nat.gcd_rec]
    have : g % 2 = 1 := hgo
    rw [this]; simp
  have h2g : 2 * g ∣ n - (Classical.choose dseq_ex) n j := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2d hgd
  have := Nat.le_of_dvd (by omega) h2g
  omega

theorem visits_n (n : ℕ) (hodd : n % 2 = 1) : ∃ J0, (Classical.choose dseq_ex) n J0 = n := by
  by_contra hne
  push Not at hne
  have key : ∀ j, (Classical.choose dseq_ex) n j < n := by
    intro j
    induction j with
    | zero =>
      have h0 : (Classical.choose dseq_ex) n 0 = 1 := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      have := hne 0
      omega
    | succ j ih =>
      have := step_le n hodd j ih
      have := hne (j + 1)
      omega
  have h1 := key n
  have h2 := dseq_ge n n
  omega

theorem dseq_shift (n J0 : ℕ) (h : (Classical.choose dseq_ex) n J0 = n) :
    ∀ i, (Classical.choose dseq_ex) n (J0 + 1 + i) = 2 * n + (Classical.choose dseq_ex) n i := by
  intro i
  induction i with
  | zero =>
    have he : (Classical.choose dseq_ex) n (J0 + 1) = (Classical.choose dseq_ex) n J0 + 1 + Nat.gcd ((Classical.choose dseq_ex) n J0) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [h, Nat.gcd_self] at he
    have h0 : (Classical.choose dseq_ex) n 0 = 1 := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [Nat.add_zero, he, h0]
    ring
  | succ i ih =>
    have he : (Classical.choose dseq_ex) n (J0 + 1 + (i + 1)) =
        (Classical.choose dseq_ex) n (J0 + 1 + i) + 1 + Nat.gcd ((Classical.choose dseq_ex) n (J0 + 1 + i)) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    have he2 : (Classical.choose dseq_ex) n (i + 1) = (Classical.choose dseq_ex) n i + 1 + Nat.gcd ((Classical.choose dseq_ex) n i) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [ih] at he
    have hg : Nat.gcd (2 * n + (Classical.choose dseq_ex) n i) n = Nat.gcd ((Classical.choose dseq_ex) n i) n := by
      rw [show 2 * n + (Classical.choose dseq_ex) n i = (Classical.choose dseq_ex) n i + n * 2 by ring, Nat.gcd_add_mul_left_left]
    rw [hg] at he
    omega

theorem dseq_shift_k (n J0 : ℕ) (h : (Classical.choose dseq_ex) n J0 = n) :
    ∀ k i, (Classical.choose dseq_ex) n (k * (J0 + 1) + i) = 2 * k * n + (Classical.choose dseq_ex) n i := by
  intro k
  induction k with
  | zero => intro i; simp
  | succ k ih =>
    intro i
    rw [show (k + 1) * (J0 + 1) + i = J0 + 1 + (k * (J0 + 1) + i) by ring,
      dseq_shift n J0 h, ih]
    ring

theorem period_test (n J0 k j : ℕ) (hn : 1 ≤ n) (hfin : finalB n = n) (hJ : (Classical.choose dseq_ex) n J0 = n)
    (hlt : k * (J0 + 1) + j < n - 1) :
    Nat.gcd (2 * (k + 1) * n + (Classical.choose dseq_ex) n j - 1) (2 * (k * (J0 + 1) + j) + 1) = 1 := by
  have hg := reform n hn hfin (k * (J0 + 1) + j) hlt
  rw [dseq_shift_k n J0 hJ] at hg
  rw [show 2 * (k + 1) * n + (Classical.choose dseq_ex) n j - 1 = 2 * n + (2 * k * n + (Classical.choose dseq_ex) n j) - 1 by ring_nf]
  exact hg

theorem per3_two (n J0 : ℕ) (hn : 1 ≤ n) (h1 : n % 3 = 1) (hfin : finalB n = n)
    (hJ : (Classical.choose dseq_ex) n J0 = n) (hlt : 2 * (J0 + 1) < n - 1) : (J0 + 1) % 3 ≠ 2 := by
  intro hm
  have hg := period_test n J0 2 0 hn hfin hJ (by omega)
  have h0 : (Classical.choose dseq_ex) n 0 = 1 := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  rw [h0] at hg
  have ha : 3 ∣ 2 * (2 + 1) * n + 1 - 1 := by omega
  have hb : 3 ∣ 2 * (2 * (J0 + 1) + 0) + 1 := by omega
  have := Nat.dvd_gcd ha hb
  rw [hg] at this
  omega

theorem per3_zero (n J0 : ℕ) (hn : 1 ≤ n) (h1 : n % 3 = 1) (hfin : finalB n = n)
    (hJ : (Classical.choose dseq_ex) n J0 = n) (hlt : (J0 + 1) + 1 < n - 1) : (J0 + 1) % 3 ≠ 0 := by
  intro hm
  have hg := period_test n J0 1 1 hn hfin hJ (by omega)
  have h3 : (Classical.choose dseq_ex) n 1 = 3 := by
    rw [dseq_succ n 0]
    have h0 : (Classical.choose dseq_ex) n 0 = 1 := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [h0, Nat.gcd_one_left]
  rw [h3] at hg
  have ha : 3 ∣ 2 * (1 + 1) * n + 3 - 1 := by omega
  have hb : 3 ∣ 2 * (1 * (J0 + 1) + 1) + 1 := by omega
  have := Nat.dvd_gcd ha hb
  rw [hg] at this
  omega

theorem per3_one (n J0 k j : ℕ) (hn : 1 ≤ n) (h1 : n % 3 = 1) (hfin : finalB n = n)
    (hJ : (Classical.choose dseq_ex) n J0 = n) (hJ1 : (J0 + 1) % 3 = 1) (hk : k < 3)
    (hlt : k * (J0 + 1) + j < n - 1)
    (hj : j % 3 = (1 + 2 * k) % 3) : (Classical.choose dseq_ex) n j % 3 ≠ (2 * j) % 3 := by
  intro hm
  have hg := period_test n J0 k j hn hfin hJ hlt
  have hd := dseq_ge n j
  obtain ⟨A, hA⟩ : ∃ A, A = k * (J0 + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (k + 1) * n := ⟨_, rfl⟩
  rw [← hA] at hg
  rw [show 2 * (k + 1) * n = 2 * B by rw [hB]; ring] at hg
  have hAm : A % 3 = k % 3 := by
    rw [hA, Nat.mul_mod, hJ1, Nat.mul_one, Nat.mod_mod]
  have hBm : B % 3 = (k + 1) % 3 := by
    rw [hB, Nat.mul_mod, h1, Nat.mul_one, Nat.mod_mod]
  have ha : 3 ∣ 2 * B + (Classical.choose dseq_ex) n j - 1 := by omega
  have hb : 3 ∣ 2 * (A + j) + 1 := by omega
  have := Nat.dvd_gcd ha hb
  rw [hg] at this
  omega

theorem pot_dvd_odd (g n : ℕ) (hodd : n % 2 = 1) (h : g ∣ n) : g % 2 = 1 := by
  obtain ⟨c, hc⟩ := h
  rcases Nat.even_or_odd g with ⟨a, ha⟩ | ⟨a, ha⟩
  · exfalso
    rw [ha] at hc
    have : n = 2 * (a * c) := by rw [hc]; ring
    omega
  · omega

theorem pot_two_periods (n J0 t : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (hJ : (Classical.choose dseq_ex) n J0 = n)
    (ht : t < J0) (hgt : 1 < Nat.gcd ((Classical.choose dseq_ex) n t) n) : 2 * J0 + 5 ≤ n := by
  have hgo := pot_dvd_odd _ n hodd (Nat.gcd_dvd_right ((Classical.choose dseq_ex) n t) n)
  have hg3 : Nat.gcd ((Classical.choose dseq_ex) n t) n ≠ 3 := by
    intro h; apply h3; rw [← h]; exact Nat.gcd_dvd_right _ _
  have key : ∀ k, 2 * (t + 1 + k) + 5 ≤ (Classical.choose dseq_ex) n (t + 1 + k) := by
    intro k
    induction k with
    | zero =>
      have he : (Classical.choose dseq_ex) n (t + 1 + 0) = (Classical.choose dseq_ex) n t + 1 + Nat.gcd ((Classical.choose dseq_ex) n t) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      have := dseq_ge n t
      omega
    | succ k ih =>
      have he : (Classical.choose dseq_ex) n (t + 1 + (k + 1)) =
          (Classical.choose dseq_ex) n (t + 1 + k) + 1 + Nat.gcd ((Classical.choose dseq_ex) n (t + 1 + k)) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      have hpos : 0 < Nat.gcd ((Classical.choose dseq_ex) n (t + 1 + k)) n :=
        Nat.gcd_pos_of_pos_left _ (by have := dseq_ge n (t + 1 + k); omega)
      omega
  obtain ⟨k, hk⟩ : ∃ k, J0 = t + 1 + k := ⟨J0 - (t + 1), by omega⟩
  have := key k
  rw [← hk, hJ] at this
  omega

theorem pot_dseq_small (n : ℕ) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    ∀ j, 2 * j + 1 ≤ n.minFac → (Classical.choose dseq_ex) n j = 2 * j + 1 := by
  intro j
  induction j with
  | zero => intro _; exact dseq_zero _
  | succ j ih =>
    intro hj
    have ihv := ih (by omega)
    have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [ihv] at hds
    have hg : Nat.gcd (2 * j + 1) n = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd (2 * j + 1) n := Nat.gcd_pos_of_pos_left _ (by omega)
      have h2 : 2 ≤ Nat.gcd (2 * j + 1) n := by omega
      have hle := Nat.minFac_le_of_dvd h2 (Nat.gcd_dvd_right _ _)
      have hle2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * j + 1) n)
      omega
    rw [hg] at hds
    omega

theorem pot_dseq_strict (n i : ℕ) : ∀ k, (Classical.choose dseq_ex) n i < (Classical.choose dseq_ex) n (i + k + 1) := by
  intro k
  induction k with
  | zero =>
    have he : (Classical.choose dseq_ex) n (i + 0 + 1) = (Classical.choose dseq_ex) n i + 1 + Nat.gcd ((Classical.choose dseq_ex) n i) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    omega
  | succ k ih =>
    have he : (Classical.choose dseq_ex) n (i + (k + 1) + 1) =
        (Classical.choose dseq_ex) n (i + k + 1) + 1 + Nat.gcd ((Classical.choose dseq_ex) n (i + k + 1)) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    omega

theorem pot_dseq_lt (n i j : ℕ) (hij : i < j) : (Classical.choose dseq_ex) n i < (Classical.choose dseq_ex) n j := by
  obtain ⟨k, hk⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  rw [hk]; exact pot_dseq_strict n i k

theorem pot_mod_of (p a b : ℕ) (hb : b < 2 * p) : (b + 2 * p * a) % (2 * p) = b := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem pot_w_le (p d : ℕ) (hp : 1 ≤ p) : (Classical.choose pot_w_ex) p d ≤ p - 1 := by
  have hlt : d % (2 * p) < 2 * p := Nat.mod_lt _ (by omega)
  obtain ⟨r, hr⟩ : ∃ r, d % (2 * p) = r := ⟨_, rfl⟩
  simp only [pot_w_def]
  rw [hr] at hlt ⊢
  split_ifs <;> omega

theorem pot_w_mul (p d e : ℕ) (hp : 1 ≤ p) (hd : d = p + 2 * p * e) : (Classical.choose pot_w_ex) p d = 0 := by
  simp only [pot_w_def]
  rw [hd, pot_mod_of p e p (by omega)]
  simp

theorem pot_w_one (p d e h : ℕ) (hph : p = 2 * h + 1) (hp : 3 ≤ p) (hd : d = 1 + 2 * p * e) :
    (Classical.choose pot_w_ex) p d = h := by
  simp only [pot_w_def]
  rw [hd, pot_mod_of p e 1 (by omega)]
  split_ifs <;> omega

theorem pot_w_ndvd (p d : ℕ) (hp : 3 ≤ p) (hpo : p % 2 = 1) (hd : d % 2 = 1) (hnd : ¬ p ∣ d) :
    1 ≤ (Classical.choose pot_w_ex) p d ∧ (Classical.choose pot_w_ex) p (d + 2) + 1 = (Classical.choose pot_w_ex) p d := by
  have hdm := Nat.div_add_mod d (2 * p)
  obtain ⟨q, hq⟩ : ∃ q, d / (2 * p) = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, d % (2 * p) = r := ⟨_, rfl⟩
  have hlt : r < 2 * p := by rw [← hr]; exact Nat.mod_lt _ (by omega)
  rw [hq, hr] at hdm
  have e2 : 2 * p * q = 2 * (p * q) := by ring
  have hro : r % 2 = 1 := by omega
  have hrp : r ≠ p := by
    intro hrp
    apply hnd
    exact ⟨2 * q + 1, by rw [← hdm, hrp]; ring⟩
  have hd2 : (d + 2) % (2 * p) = (if r + 2 < 2 * p then r + 2 else 1) := by
    split_ifs with hc
    · have : d + 2 = (r + 2) + 2 * p * q := by omega
      rw [this, pot_mod_of p q (r + 2) hc]
    · have e3 : 2 * p * (q + 1) = 2 * p * q + 2 * p := by ring
      have : d + 2 = 1 + 2 * p * (q + 1) := by omega
      rw [this, pot_mod_of p (q + 1) 1 (by omega)]
  simp only [pot_w_def]
  rw [hr, hd2]
  split_ifs <;> omega

theorem pot_odd_mul (p c : ℕ) (h : (p * c) % 2 = 1) : ∃ e, p * c = p + 2 * p * e := by
  rcases Nat.even_or_odd c with ⟨e, he⟩ | ⟨e, he⟩
  · exfalso
    subst he
    have : p * (e + e) = 2 * (p * e) := by ring
    omega
  · exact ⟨e, by subst he; ring⟩

theorem pot_step_plain (n p j : ℕ) (hodd : n % 2 = 1) (hpn : p ∣ n) (hp : 3 ≤ p)
    (hpo : p % 2 = 1) (hg : Nat.gcd ((Classical.choose dseq_ex) n j) n = 1) :
    (Classical.choose pot_psi_ex) n p (j + 1) = (Classical.choose pot_psi_ex) n p j := by
  have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  rw [hg] at hds
  have hnd : ¬ p ∣ (Classical.choose dseq_ex) n j := by
    intro hd
    have h1 := Nat.dvd_gcd hd hpn
    rw [hg] at h1
    have := Nat.le_of_dvd one_pos h1
    omega
  obtain ⟨h1, h2⟩ := pot_w_ndvd p ((Classical.choose dseq_ex) n j) hp hpo (dseq_odd n hodd j) hnd
  have e : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 2 := by omega
  simp only [pot_psi_def]
  rw [e]
  push_cast
  omega

theorem pot_step_ndvd (n p j : ℕ) (hodd : n % 2 = 1) (hn : 1 < n) (hp : p = n.minFac)
    (hp3 : 3 ≤ p) (hpo : p % 2 = 1)
    (hg1 : 1 < Nat.gcd ((Classical.choose dseq_ex) n j) n) (hnd : ¬ p ∣ Nat.gcd ((Classical.choose dseq_ex) n j) n) :
    (Classical.choose pot_psi_ex) n p j + 2 ≤ (Classical.choose pot_psi_ex) n p (j + 1) := by
  have hpn : p ∣ n := by rw [hp]; exact Nat.minFac_dvd n
  have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  have hgo := pot_dvd_odd _ n hodd (Nat.gcd_dvd_right ((Classical.choose dseq_ex) n j) n)
  have hpg : p ≤ Nat.gcd ((Classical.choose dseq_ex) n j) n := by
    rw [hp]; exact Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hne : Nat.gcd ((Classical.choose dseq_ex) n j) n ≠ p := by
    intro h; apply hnd; rw [h]
  have hnd2 : ¬ p ∣ (Classical.choose dseq_ex) n j := by
    intro hd; exact hnd (Nat.dvd_gcd hd hpn)
  obtain ⟨h1, _⟩ := pot_w_ndvd p ((Classical.choose dseq_ex) n j) hp3 hpo (dseq_odd n hodd j) hnd2
  have h3 := pot_w_le p ((Classical.choose dseq_ex) n (j + 1)) (by omega)
  simp only [pot_psi_def]
  rw [hds] at h3 ⊢
  push_cast
  omega

theorem pot_step_dvd (n p h j : ℕ) (hodd : n % 2 = 1) (hpn : p ∣ n) (hph : p = 2 * h + 1)
    (hp3 : 3 ≤ p) (hpg : p ∣ Nat.gcd ((Classical.choose dseq_ex) n j) n) :
    (Classical.choose pot_psi_ex) n p j + ((h : ℤ) - 1) ≤ (Classical.choose pot_psi_ex) n p (j + 1) := by
  have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  have hgo := pot_dvd_odd _ n hodd (Nat.gcd_dvd_right ((Classical.choose dseq_ex) n j) n)
  have hdo := dseq_odd n hodd j
  obtain ⟨c, hc⟩ := dvd_trans hpg (Nat.gcd_dvd_left ((Classical.choose dseq_ex) n j) n)
  obtain ⟨c', hc'⟩ := hpg
  rw [hc] at hdo
  rw [hc'] at hgo
  obtain ⟨e, he⟩ := pot_odd_mul p c hdo
  obtain ⟨f, hf⟩ := pot_odd_mul p c' hgo
  have hw0 : (Classical.choose pot_w_ex) p ((Classical.choose dseq_ex) n j) = 0 := pot_w_mul p _ e (by omega) (by rw [hc, he])
  have ee : 2 * p * (e + f + 1) = 2 * p * e + 2 * p * f + 2 * p := by ring
  have hw1 : (Classical.choose pot_w_ex) p ((Classical.choose dseq_ex) n (j + 1)) = h :=
    pot_w_one p _ (e + f + 1) h hph hp3 (by rw [hds, hc', hc, he, hf]; omega)
  simp only [pot_psi_def]
  rw [hw0, hw1, hds, hc']
  push_cast
  have hpc : (p : ℤ) ≤ (p : ℤ) * (c' : ℤ) := by exact_mod_cast (show p ≤ p * c' by omega)
  have hph' : (p : ℤ) = 2 * (h : ℤ) + 1 := by exact_mod_cast hph
  linarith

theorem pot_step_hit (n p h j : ℕ) (hodd : n % 2 = 1) (hn : 1 < n) (hp : p = n.minFac)
    (hph : p = 2 * h + 1) (hp5 : 5 ≤ p) (hg1 : 1 < Nat.gcd ((Classical.choose dseq_ex) n j) n) :
    (Classical.choose pot_psi_ex) n p j + 1 ≤ (Classical.choose pot_psi_ex) n p (j + 1) := by
  have hpn : p ∣ n := by rw [hp]; exact Nat.minFac_dvd n
  by_cases hd : p ∣ Nat.gcd ((Classical.choose dseq_ex) n j) n
  · have := pot_step_dvd n p h j hodd hpn hph (by omega) hd
    have hh : (2 : ℤ) ≤ h := by omega
    linarith
  · have := pot_step_ndvd n p j hodd hn hp (by omega) (by omega) hg1 hd
    linarith

theorem pot_step_mono (n p h j : ℕ) (hodd : n % 2 = 1) (hn : 1 < n) (hp : p = n.minFac)
    (hph : p = 2 * h + 1) (hp5 : 5 ≤ p) :
    (Classical.choose pot_psi_ex) n p j ≤ (Classical.choose pot_psi_ex) n p (j + 1) := by
  have hpn : p ∣ n := by rw [hp]; exact Nat.minFac_dvd n
  have hpos : 0 < Nat.gcd ((Classical.choose dseq_ex) n j) n :=
    Nat.gcd_pos_of_pos_left _ (by have := dseq_ge n j; omega)
  by_cases h1 : Nat.gcd ((Classical.choose dseq_ex) n j) n = 1
  · rw [pot_step_plain n p j hodd hpn (by omega) (by omega) h1]
  · have := pot_step_hit n p h j hodd hn hp hph hp5 (by omega)
    linarith

theorem pot_psi_le (n p h i j : ℕ) (hodd : n % 2 = 1) (hn : 1 < n) (hp : p = n.minFac)
    (hph : p = 2 * h + 1) (hp5 : 5 ≤ p) (hij : i ≤ j) :
    (Classical.choose pot_psi_ex) n p i ≤ (Classical.choose pot_psi_ex) n p j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k := ⟨j - i, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have := pot_step_mono n p h (i + k) hodd hn hp hph hp5
    have := ih (by omega)
    rw [← add_assoc]
    linarith

theorem pot_chain3 (n p h a b c J0 : ℕ) (hodd : n % 2 = 1) (hn : 1 < n) (hp : p = n.minFac)
    (hph : p = 2 * h + 1) (hp5 : 5 ≤ p) (hab : a < b) (hbc : b < c) (hc : c < J0) :
    ((Classical.choose pot_psi_ex) n p (a + 1) - (Classical.choose pot_psi_ex) n p a) + ((Classical.choose pot_psi_ex) n p (b + 1) - (Classical.choose pot_psi_ex) n p b)
      + ((Classical.choose pot_psi_ex) n p (c + 1) - (Classical.choose pot_psi_ex) n p c) ≤ (Classical.choose pot_psi_ex) n p J0 - (Classical.choose pot_psi_ex) n p 0 := by
  have h1 := pot_psi_le n p h 0 a hodd hn hp hph hp5 (by omega)
  have h2 := pot_psi_le n p h (a + 1) b hodd hn hp hph hp5 (by omega)
  have h3 := pot_psi_le n p h (b + 1) c hodd hn hp hph hp5 (by omega)
  have h4 := pot_psi_le n p h (c + 1) J0 hodd hn hp hph hp5 (by omega)
  linarith

theorem pot_three (n p h x y z J0 : ℕ) (hodd : n % 2 = 1) (hn : 1 < n) (hp : p = n.minFac)
    (hph : p = 2 * h + 1) (hp5 : 5 ≤ p) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : x < J0) (hy : y < J0) (hz : z < J0) :
    ((Classical.choose pot_psi_ex) n p (x + 1) - (Classical.choose pot_psi_ex) n p x) + ((Classical.choose pot_psi_ex) n p (y + 1) - (Classical.choose pot_psi_ex) n p y)
      + ((Classical.choose pot_psi_ex) n p (z + 1) - (Classical.choose pot_psi_ex) n p z) ≤ (Classical.choose pot_psi_ex) n p J0 - (Classical.choose pot_psi_ex) n p 0 := by
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;>
  rcases Nat.lt_or_gt_of_ne hyz with h2 | h2 <;>
  rcases Nat.lt_or_gt_of_ne hxz with h3 | h3
  · have := pot_chain3 n p h x y z J0 hodd hn hp hph hp5 h1 h2 hz; linarith
  · omega
  · have := pot_chain3 n p h x z y J0 hodd hn hp hph hp5 h3 h2 hy; linarith
  · have := pot_chain3 n p h z x y J0 hodd hn hp hph hp5 h3 h1 hy; linarith
  · have := pot_chain3 n p h y x z J0 hodd hn hp hph hp5 h1 h3 hz; linarith
  · have := pot_chain3 n p h y z x J0 hodd hn hp hph hp5 h2 h3 hx; linarith
  · omega
  · have := pot_chain3 n p h z y x J0 hodd hn hp hph hp5 h2 h1 hx; linarith

theorem pot_three_periods (n J0 u t : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (hn : 1 < n)
    (hJ : (Classical.choose dseq_ex) n J0 = n) (hu : u + 1 < J0)
    (hgu : 1 < Nat.gcd ((Classical.choose dseq_ex) n u) n) (hgu1 : 1 < Nat.gcd ((Classical.choose dseq_ex) n (u + 1)) n)
    (ht : t < J0) (htu : t ≠ u) (htu1 : t ≠ u + 1) (hgt : 1 < Nat.gcd ((Classical.choose dseq_ex) n t) n) :
    3 * (J0 + 1) ≤ n := by
  obtain ⟨p, hp⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  have hpp : p.Prime := by rw [hp]; exact Nat.minFac_prime (by omega)
  have hpn : p ∣ n := by rw [hp]; exact Nat.minFac_dvd n
  have hpo := pot_dvd_odd p n hodd hpn
  have hp2 := hpp.two_le
  have hp3 : p ≠ 3 := by intro h; apply h3; rw [← h]; exact hpn
  have hp5 : 5 ≤ p := by omega
  obtain ⟨h, hph⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  
  have hdu : (Classical.choose dseq_ex) n u < n := by have := pot_dseq_lt n u J0 (by omega); omega
  have hgule : Nat.gcd ((Classical.choose dseq_ex) n u) n ≤ (Classical.choose dseq_ex) n u :=
    Nat.le_of_dvd (by have := dseq_ge n u; omega) (Nat.gcd_dvd_left _ _)
  have hpgu : p ≤ Nat.gcd ((Classical.choose dseq_ex) n u) n := by
    rw [hp]; exact Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  
  have hsh : (Classical.choose dseq_ex) n h = p := by
    rw [hph]; exact pot_dseq_small n hodd (by omega) h (by omega)
  have hhJ : h < J0 := by
    by_contra hc
    rcases Nat.lt_or_ge J0 h with hc2 | hc2
    · have := pot_dseq_lt n J0 h hc2; omega
    · have : J0 = h := by omega
      subst this; omega
  have hgh : p ∣ Nat.gcd ((Classical.choose dseq_ex) n h) n := by
    rw [hsh, Nat.gcd_eq_left hpn]
  
  have hnot : ¬ (p ∣ Nat.gcd ((Classical.choose dseq_ex) n u) n ∧ p ∣ Nat.gcd ((Classical.choose dseq_ex) n (u + 1)) n) := by
    rintro ⟨ha, hb⟩
    have ha' := dvd_trans ha (Nat.gcd_dvd_left _ _)
    have hb' := dvd_trans hb (Nat.gcd_dvd_left _ _)
    have hds : (Classical.choose dseq_ex) n (u + 1) = (Classical.choose dseq_ex) n u + 1 + Nat.gcd ((Classical.choose dseq_ex) n u) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [hds] at hb'
    have h1 : p ∣ (Classical.choose dseq_ex) n u + Nat.gcd ((Classical.choose dseq_ex) n u) n := dvd_add ha' ha
    have h2 : p ∣ 1 := by
      have e : (Classical.choose dseq_ex) n u + 1 + Nat.gcd ((Classical.choose dseq_ex) n u) n = ((Classical.choose dseq_ex) n u + Nat.gcd ((Classical.choose dseq_ex) n u) n) + 1 := by
        omega
      rw [e] at hb'
      exact (Nat.dvd_add_right h1).mp hb'
    have := Nat.le_of_dvd one_pos h2
    omega
  
  have Gh := pot_step_dvd n p h h hodd hpn hph (by omega) hgh
  have Gu := pot_step_hit n p h u hodd hn hp hph hp5 hgu
  have Gu1 := pot_step_hit n p h (u + 1) hodd hn hp hph hp5 hgu1
  have Gt := pot_step_hit n p h t hodd hn hp hph hp5 hgt
  have Gpair : (Classical.choose pot_psi_ex) n p u + 1 + (Classical.choose pot_psi_ex) n p (u + 1) + 2 ≤
      (Classical.choose pot_psi_ex) n p (u + 1) + (Classical.choose pot_psi_ex) n p (u + 1 + 1) := by
    by_cases ha : p ∣ Nat.gcd ((Classical.choose dseq_ex) n u) n
    · have hb : ¬ p ∣ Nat.gcd ((Classical.choose dseq_ex) n (u + 1)) n := fun hb => hnot ⟨ha, hb⟩
      have := pot_step_ndvd n p (u + 1) hodd hn hp (by omega) hpo hgu1 hb
      linarith
    · have := pot_step_ndvd n p u hodd hn hp (by omega) hpo hgu ha
      linarith
  
  have hP0 : (Classical.choose pot_psi_ex) n p 0 = 1 - (h : ℤ) := by
    have hw : (Classical.choose pot_w_ex) p ((Classical.choose dseq_ex) n 0) = h := by rw [dseq_zero]; exact pot_w_one p 1 0 h hph (by omega) (by omega)
    simp only [pot_psi_def]
    rw [hw]
    simp [dseq_zero, dseq_succ]
  have hPJ : (Classical.choose pot_psi_ex) n p J0 = (n : ℤ) - 3 * (J0 : ℤ) := by
    obtain ⟨c, hc⟩ := hpn
    have hno : (p * c) % 2 = 1 := by rw [← hc]; exact hodd
    obtain ⟨e, he⟩ := pot_odd_mul p c hno
    have hw : (Classical.choose pot_w_ex) p ((Classical.choose dseq_ex) n J0) = 0 := pot_w_mul p _ e (by omega) (by rw [hJ, hc, he])
    simp only [pot_psi_def]
    rw [hw, hJ]
    simp
  have hsum : (n : ℤ) - 3 * (J0 : ℤ) ≥ 3 := by
    by_cases hhu : h = u
    · have hz : (h : ℤ) = (u : ℤ) := by exact_mod_cast hhu
      rw [hhu] at Gh hgh
      push_cast at Gh
      have := pot_three n p h u (u + 1) t J0 hodd hn hp hph hp5 (by omega) (by omega)
        (by omega) (by omega) hu ht
      have := pot_step_ndvd n p (u + 1) hodd hn hp (by omega) hpo hgu1
        (fun hb => hnot ⟨hgh, hb⟩)
      linarith
    · by_cases hhu1 : h = u + 1
      · have hz : (h : ℤ) = (u : ℤ) + 1 := by exact_mod_cast hhu1
        rw [hhu1] at Gh hgh
        push_cast at Gh
        have := pot_three n p h u (u + 1) t J0 hodd hn hp hph hp5 (by omega)
          (by omega) (by omega) (by omega) hu ht
        have := pot_step_ndvd n p u hodd hn hp (by omega) hpo hgu (fun ha => hnot ⟨ha, hgh⟩)
        linarith
      · have := pot_three n p h h u (u + 1) J0 hodd hn hp hph hp5 hhu (by omega) hhu1
          hhJ (by omega) hu
        linarith
  omega

theorem s1_gcd_mod3_cases (n a : ℕ) (h3 : ¬ 3 ∣ n) :
    Nat.gcd a n % 3 = 1 ∨ Nat.gcd a n % 3 = 2 := by
  have : ¬ 3 ∣ Nat.gcd a n := fun h => h3 (dvd_trans h (Nat.gcd_dvd_right _ _))
  omega

theorem s1_dseq_mod3 (n : ℕ) (h3 : ¬ 3 ∣ n) :
    ∀ j, (Classical.choose dseq_ex) n j % 3 = (2 * j + 1 + (Classical.choose s1_N2_ex) n j) % 3 := by
  intro j
  induction j with
  | zero => simp [s1_N2_zero, s1_N2_succ, dseq_zero, dseq_succ]
  | succ j ih =>
    have e : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    have eN : (Classical.choose s1_N2_ex) n (j + 1) =
        (Classical.choose s1_N2_ex) n j + (if Nat.gcd ((Classical.choose dseq_ex) n j) n % 3 = 2 then 1 else 0) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rcases s1_gcd_mod3_cases n ((Classical.choose dseq_ex) n j) h3 with hg | hg
    · rw [if_neg (by omega)] at eN
      omega
    · rw [if_pos hg] at eN
      omega

theorem s1_step (n j : ℕ) :
    (Classical.choose s1_N2_ex) n j ≤ (Classical.choose s1_N2_ex) n (j + 1) ∧ (Classical.choose s1_N2_ex) n (j + 1) ≤ (Classical.choose s1_N2_ex) n j + 1 ∧
    ((Classical.choose s1_N2_ex) n (j + 1) = (Classical.choose s1_N2_ex) n j + 1 → Nat.gcd ((Classical.choose dseq_ex) n j) n % 3 = 2) := by
  have eN : (Classical.choose s1_N2_ex) n (j + 1) =
      (Classical.choose s1_N2_ex) n j + (if Nat.gcd ((Classical.choose dseq_ex) n j) n % 3 = 2 then 1 else 0) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  by_cases hg : Nat.gcd ((Classical.choose dseq_ex) n j) n % 3 = 2
  · rw [if_pos hg] at eN
    exact ⟨by omega, by omega, fun _ => hg⟩
  · rw [if_neg hg] at eN
    exact ⟨by omega, by omega, fun h => by omega⟩

theorem s1_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) : (Classical.choose s1_N2_ex) n a ≤ (Classical.choose s1_N2_ex) n b :=
  (monotone_nat_of_le_succ (fun j => (s1_step n j).1)) h

theorem s1_cross (n c b : ℕ) (hb : c + 1 ≤ (Classical.choose s1_N2_ex) n b) :
    ∃ u, u < b ∧ (Classical.choose s1_N2_ex) n u = c ∧ (Classical.choose s1_N2_ex) n (u + 1) = c + 1 := by
  have hex : ∃ m, c + 1 ≤ (Classical.choose s1_N2_ex) n m := ⟨b, hb⟩
  have hm := Nat.find_spec hex
  have hmb : Nat.find hex ≤ b := Nat.find_min' hex hb
  obtain ⟨u, hu⟩ : ∃ u, Nat.find hex = u + 1 := by
    rcases h : Nat.find hex with _ | u
    · rw [h] at hm
      simp [s1_N2_zero, s1_N2_succ] at hm
    · exact ⟨u, rfl⟩
  have hlt : ¬ c + 1 ≤ (Classical.choose s1_N2_ex) n u := Nat.find_min hex (by omega)
  rw [hu] at hm
  have hs := s1_step n u
  exact ⟨u, by omega, by omega, by omega⟩

theorem s1_core (n J0 : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hJ : (Classical.choose dseq_ex) n J0 = n)
    (hT : ∃ i, i < J0 ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2)
    (hrange : 2 * J0 + 5 ≤ n)
    (hpot : ∀ u t, u + 1 < J0 → 1 < Nat.gcd ((Classical.choose dseq_ex) n u) n → 1 < Nat.gcd ((Classical.choose dseq_ex) n (u + 1)) n →
      t < J0 → t ≠ u → t ≠ u + 1 → 1 < Nat.gcd ((Classical.choose dseq_ex) n t) n → 3 * (J0 + 1) ≤ n) :
    finalB n ≠ n := by
  intro hfin
  have h3 : ¬ 3 ∣ n := by omega
  have hn : 1 ≤ n := by omega
  obtain ⟨i, hi, hgi⟩ := hT
  have hT1 : 1 ≤ (Classical.choose s1_N2_ex) n J0 := by
    have eN : (Classical.choose s1_N2_ex) n (i + 1) =
        (Classical.choose s1_N2_ex) n i + (if Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2 then 1 else 0) := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [if_pos hgi] at eN
    have := s1_mono n (show i + 1 ≤ J0 by omega)
    omega
  have hm := s1_dseq_mod3 n h3 J0
  rw [hJ] at hm
  have hTm : (Classical.choose s1_N2_ex) n J0 % 3 = J0 % 3 := by omega
  have hz := per3_zero n J0 hn h1 hfin hJ (by omega)
  have htw := per3_two n J0 hn h1 hfin hJ (by omega)
  have hT0 : (Classical.choose s1_N2_ex) n J0 % 3 = 0 := by omega
  have hJ1 : (J0 + 1) % 3 = 1 := by omega
  have hT3 : 3 ≤ (Classical.choose s1_N2_ex) n J0 := by omega
  obtain ⟨u, hu, hNu, hNu1⟩ := s1_cross n 1 J0 (by omega)
  have huJ : u + 1 < J0 := by
    by_contra hc
    have := s1_mono n (show J0 ≤ u + 1 by omega)
    omega
  have hgu : Nat.gcd ((Classical.choose dseq_ex) n u) n % 3 = 2 := (s1_step n u).2.2 (by omega)
  obtain ⟨t, ht, hNt, hNt1⟩ := s1_cross n 0 u (by omega)
  have hgt : Nat.gcd ((Classical.choose dseq_ex) n t) n % 3 = 2 := (s1_step n t).2.2 (by omega)
  have hmj := s1_dseq_mod3 n h3 (u + 1)
  rw [hNu1] at hmj
  have hdj : (Classical.choose dseq_ex) n (u + 1) % 3 = (2 * (u + 1)) % 3 := by omega
  have hmod : (u + 1) % 3 = 0 ∨ (u + 1) % 3 = 1 ∨ (u + 1) % 3 = 2 := by omega
  rcases hmod with h0 | h1' | h2
  · exact per3_one n J0 1 (u + 1) hn h1 hfin hJ hJ1 (by norm_num)
      (by rw [one_mul]; omega) (by omega) hdj
  · exact per3_one n J0 0 (u + 1) hn h1 hfin hJ hJ1 (by norm_num)
      (by rw [zero_mul]; omega) (by omega) hdj
  · have hs := s1_step n (u + 1)
    have hs1 : (Classical.choose s1_N2_ex) n (u + 1) ≤ (Classical.choose s1_N2_ex) n (u + 2) := hs.1
    have hs2 : (Classical.choose s1_N2_ex) n (u + 2) ≤ (Classical.choose s1_N2_ex) n (u + 1) + 1 := hs.2.1
    by_cases hN2 : (Classical.choose s1_N2_ex) n (u + 2) = 2
    · have hu2 : u + 2 < J0 := by
        by_contra hc
        have := s1_mono n (show J0 ≤ u + 2 by omega)
        omega
      have hmj2 := s1_dseq_mod3 n h3 (u + 2)
      rw [hN2] at hmj2
      have hdj2 : (Classical.choose dseq_ex) n (u + 2) % 3 = (2 * (u + 2)) % 3 := by omega
      exact per3_one n J0 1 (u + 2) hn h1 hfin hJ hJ1 (by norm_num)
        (by rw [one_mul]; omega) (by omega) hdj2
    · have hg1 : Nat.gcd ((Classical.choose dseq_ex) n (u + 1)) n % 3 = 2 := hs.2.2 (show (Classical.choose s1_N2_ex) n (u + 2) = (Classical.choose s1_N2_ex) n (u + 1) + 1 by omega)
      have hbig := hpot u t huJ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      have hlt : 2 * (J0 + 1) + (u + 1) < n - 1 := by omega
      exact per3_one n J0 2 (u + 1) hn h1 hfin hJ hJ1 (by norm_num)
        hlt (by omega) hdj

theorem s1_step1 (n : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1)
    (hT : ∃ i, (Classical.choose dseq_ex) n i < n ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2) : finalB n ≠ n := by
  obtain ⟨J0, hJ⟩ := visits_n n hodd
  obtain ⟨i, hi, hg⟩ := hT
  have hiJ : i < J0 := by
    by_contra hcon
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hcon) with h | h
    · rw [← h, hJ] at hi; omega
    · have := pot_dseq_lt n J0 i h
      rw [hJ] at this; omega
  have h3 : ¬ 3 ∣ n := by omega
  have hg1 : 1 < Nat.gcd ((Classical.choose dseq_ex) n i) n := by omega
  have hr := pot_two_periods n J0 i hodd h3 hJ hiJ hg1
  have hn : 1 < n := by omega
  exact s1_core n J0 hodd h1 hJ ⟨i, hiJ, hg⟩ hr
    (fun u t hu a b ht c d e => pot_three_periods n J0 u t hodd h3 hn hJ hu a b ht c d e)

theorem s1_minfac (n : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hp : n.minFac % 3 = 2) : finalB n ≠ n := by
  apply s1_step1 n hodd h1
  have hp' := Nat.minFac_prime (by omega : n ≠ 1)
  have hdvd := Nat.minFac_dvd n
  have hpodd : n.minFac % 2 = 1 := by
    rcases hp'.eq_two_or_odd with h | h
    · rw [h] at hdvd; omega
    · exact h
  have hle := Nat.minFac_le (by omega : 0 < n)
  have hne : n.minFac ≠ n := by
    intro h
    exact hcomp (Nat.prime_def_minFac.mpr ⟨by omega, h⟩)
  have e : 2 * ((n.minFac - 1) / 2) + 1 = n.minFac := by omega
  have hs := pot_dseq_small n hodd (by omega) ((n.minFac - 1) / 2) (by omega)
  rw [e] at hs
  refine ⟨(n.minFac - 1) / 2, ?_, ?_⟩
  · rw [hs]; omega
  · rw [hs, Nat.gcd_eq_left hdvd]; exact hp

theorem gb_dvd_mod3 (a : ℕ) (ha : ∀ r, r.Prime → r ∣ a → r % 3 = 1) (ha0 : a ≠ 0) :
    ∀ g, g ∣ a → g % 3 = 1 := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg
    by_cases h1 : g = 1
    · subst h1; rfl
    have hg0 : g ≠ 0 := by rintro rfl; exact ha0 (zero_dvd_iff.mp hg)
    have hp := Nat.minFac_prime h1
    have hpd : g.minFac ∣ g := Nat.minFac_dvd g
    have h2' := ha _ hp (dvd_trans hpd hg)
    generalize g.minFac = p at hp hpd h2'
    obtain ⟨c, hc⟩ := hpd
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hg0 hc
    have hclt : c < g := by
      have := hp.two_le
      rw [hc]; nlinarith [Nat.pos_of_ne_zero hc0]
    have hca : c ∣ a := dvd_trans ⟨p, by rw [hc]; ring⟩ hg
    have h1' := ih c hclt hca
    rw [hc, Nat.mul_mod, h1', h2']

theorem gb_agree (n a m : ℕ) (hn : n = a * m) (hcop : Nat.Coprime a m) :
    ∀ k, (∀ i < k, Nat.gcd ((Classical.choose dseq_ex) n i) m = 1) → ∀ i ≤ k, (Classical.choose dseq_ex) n i = (Classical.choose dseq_ex) a i := by
  intro k
  induction k with
  | zero =>
    intro _ i hi
    have : i = 0 := by omega
    subst this; rw [dseq_zero, dseq_zero]
  | succ k ih =>
    intro h i hi
    rcases Nat.lt_or_ge i (k + 1) with hlt | hge
    · exact ih (fun j hj => h j (by omega)) i (by omega)
    · have hik : i = k + 1 := by omega
      subst hik
      have hk := ih (fun j hj => h j (by omega)) k le_rfl
      have e1 : (Classical.choose dseq_ex) n (k + 1) = (Classical.choose dseq_ex) n k + 1 + Nat.gcd ((Classical.choose dseq_ex) n k) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      have e2 : (Classical.choose dseq_ex) a (k + 1) = (Classical.choose dseq_ex) a k + 1 + Nat.gcd ((Classical.choose dseq_ex) a k) a := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      have hg : Nat.gcd ((Classical.choose dseq_ex) n k) n = Nat.gcd ((Classical.choose dseq_ex) n k) a := by
        have hc := Nat.Coprime.gcd_mul ((Classical.choose dseq_ex) n k) hcop
        rw [← hn, h k (by omega), mul_one] at hc
        exact hc
      rw [e1, e2, hg, hk]

theorem gb_prefix (n a m q : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hn : n = a * m)
    (ha : ∀ r, r.Prime → r ∣ a → r % 3 = 1)
    (hq : q.Prime) (hqm : q ∣ m) (hq2 : q % 3 = 2) (haq : a < q)
    (hm : ∀ r, r.Prime → r ∣ m → q ≤ r ∧ (r % 3 = 2 ∨ a * q < r)) :
    ∃ i, (Classical.choose dseq_ex) n i < n ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2 := by
  have hn0 : n ≠ 0 := by omega
  have ha0 : a ≠ 0 := by rintro rfl; simp at hn; omega
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn; omega
  have hadvd : a ∣ n := ⟨m, hn⟩
  have hmdvd : m ∣ n := ⟨a, by rw [hn]; ring⟩
  have haodd : a % 2 = 1 := pot_dvd_odd a n hodd hadvd
  have hqodd : q % 2 = 1 := pot_dvd_odd q n hodd (dvd_trans hqm hmdvd)
  have hcop : Nat.Coprime a m := by
    apply Nat.coprime_of_dvd
    intro r hr hra hrm
    have h1 := (hm r hr hrm).1
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hra
    omega
  obtain ⟨J0, hJ⟩ := visits_n a haodd
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  set K := k * (J0 + 1) + J0 with hKdef
  have hK : (Classical.choose dseq_ex) a K = a * q := by
    rw [hKdef, dseq_shift_k a J0 hJ k J0, hJ, hk]; ring
  have hcontra : (∀ i < K + 1, Nat.gcd ((Classical.choose dseq_ex) n i) m = 1) → False := by
    intro h
    have hag := gb_agree n a m hn hcop (K + 1) h K (by omega)
    have hg := h K (by omega)
    rw [hag, hK] at hg
    have : q ∣ Nat.gcd (a * q) m := Nat.dvd_gcd (dvd_mul_left q a) hqm
    rw [hg] at this
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hex : ∃ i, Nat.gcd ((Classical.choose dseq_ex) n i) m ≠ 1 := by
    by_contra hne
    push Not at hne
    exact hcontra (fun i _ => hne i)
  classical
  set i0 := Nat.find hex with hi0
  have hP : Nat.gcd ((Classical.choose dseq_ex) n i0) m ≠ 1 := Nat.find_spec hex
  have hmin : ∀ i < i0, Nat.gcd ((Classical.choose dseq_ex) n i) m = 1 := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hi0K : i0 ≤ K := by
    by_contra hc
    exact hcontra (fun i hi => hmin i (by omega))
  have hE : (Classical.choose dseq_ex) n i0 = (Classical.choose dseq_ex) a i0 := gb_agree n a m hn hcop i0 hmin i0 le_rfl
  set E := (Classical.choose dseq_ex) n i0 with hEdef
  have hEle : E ≤ a * q := by
    rw [hE, ← hK]
    rcases Nat.eq_or_lt_of_le hi0K with h | h
    · rw [h]
    · exact (pot_dseq_lt a i0 K h).le
  have hEpos : 0 < E := by have := dseq_ge n i0; omega
  set g2 := Nat.gcd E m with hg2
  have hg20 : g2 ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm0)).ne'
  have hr := Nat.minFac_prime hP
  have hrg : g2.minFac ∣ g2 := Nat.minFac_dvd g2
  set r := g2.minFac with hrdef
  have hrm : r ∣ m := dvd_trans hrg (Nat.gcd_dvd_right E m)
  have hrE : r ∣ E := dvd_trans hrg (Nat.gcd_dvd_left E m)
  have hrle : r ≤ E := Nat.le_of_dvd hEpos hrE
  obtain ⟨hqr, hr3⟩ := hm r hr hrm
  have hr2 : r % 3 = 2 := by
    rcases hr3 with h | h
    · exact h
    · omega
  have hg2r : g2 = r := by
    obtain ⟨t, ht⟩ := hrg
    by_cases ht1 : t = 1
    · rw [ht, ht1, mul_one]
    exfalso
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hg20 ht
    have hr' := Nat.minFac_prime ht1
    have htd : t.minFac ∣ t := Nat.minFac_dvd t
    have hr'm : t.minFac ∣ m :=
      dvd_trans htd (dvd_trans ⟨r, by rw [← hg2, ht]; ring⟩ (Nat.gcd_dvd_right E m))
    have hq' := (hm _ hr' hr'm).1
    have hrr' : r * t.minFac ∣ E :=
      dvd_trans (mul_dvd_mul_left r htd) (by rw [← ht]; exact Nat.gcd_dvd_left E m)
    have hle := Nat.le_of_dvd hEpos hrr'
    have h3 : q * t.minFac ≤ r * t.minFac := Nat.mul_le_mul_right _ hqr
    have h4 : a * q < q * t.minFac := by nlinarith
    omega
  have hgn : Nat.gcd E n = Nat.gcd E a * r := by
    rw [hn, Nat.Coprime.gcd_mul _ hcop, ← hg2, hg2r]
  have ha1 := gb_dvd_mod3 a ha ha0 (Nat.gcd E a) (Nat.gcd_dvd_right E a)
  have hmod : Nat.gcd E n % 3 = 2 := by
    rw [hgn, Nat.mul_mod, ha1, hr2]
  refine ⟨i0, ?_, hmod⟩
  have hqm' : q ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqm
  have hEn : E ≤ n := by
    rw [hn]; exact le_trans hEle (Nat.mul_le_mul_left a hqm')
  rcases Nat.eq_or_lt_of_le hEn with h | h
  · rw [h, Nat.gcd_self] at hmod; omega
  · exact h

theorem gb_prefix_fails (n a m q : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hn : n = a * m)
    (ha : ∀ r, r.Prime → r ∣ a → r % 3 = 1)
    (hq : q.Prime) (hqm : q ∣ m) (hq2 : q % 3 = 2) (haq : a < q)
    (hm : ∀ r, r.Prime → r ∣ m → q ≤ r ∧ (r % 3 = 2 ∨ a * q < r)) :
    finalB n ≠ n :=
  s1_step1 n hodd h1 (gb_prefix n a m q hodd h1 hn ha hq hqm hq2 haq hm)

theorem gb_witness (n a m K : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hn : n = a * m)
    (hcop : Nat.Coprime a m)
    (ha : ∀ r, r.Prime → r ∣ a → r % 3 = 1)
    (hK : Nat.gcd ((Classical.choose dseq_ex) a K) m ≠ 1)
    (hm : ∀ t, t ∣ m → t ≤ (Classical.choose dseq_ex) a K → t = 1 ∨ (t.Prime ∧ t % 3 = 2)) :
    ∃ i, (Classical.choose dseq_ex) n i < n ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2 := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hn; omega
  have hmdvd : m ∣ n := ⟨a, by rw [hn]; ring⟩
  have hcontra : (∀ i < K + 1, Nat.gcd ((Classical.choose dseq_ex) n i) m = 1) → False := by
    intro h
    have hag := gb_agree n a m hn hcop (K + 1) h K (by omega)
    have hg := h K (by omega)
    rw [hag] at hg
    exact hK hg
  have hex : ∃ i, Nat.gcd ((Classical.choose dseq_ex) n i) m ≠ 1 := by
    by_contra hne
    push Not at hne
    exact hcontra (fun i _ => hne i)
  classical
  set i0 := Nat.find hex with hi0
  have hP : Nat.gcd ((Classical.choose dseq_ex) n i0) m ≠ 1 := Nat.find_spec hex
  have hmin : ∀ i < i0, Nat.gcd ((Classical.choose dseq_ex) n i) m = 1 := by
    intro i hi
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hi0K : i0 ≤ K := by
    by_contra hc
    exact hcontra (fun i hi => hmin i (by omega))
  have hE : (Classical.choose dseq_ex) n i0 = (Classical.choose dseq_ex) a i0 := gb_agree n a m hn hcop i0 hmin i0 le_rfl
  set E := (Classical.choose dseq_ex) n i0 with hEdef
  have hEle : E ≤ (Classical.choose dseq_ex) a K := by
    rw [hE]
    rcases Nat.eq_or_lt_of_le hi0K with h | h
    · rw [h]
    · exact (pot_dseq_lt a i0 K h).le
  have hEpos : 0 < E := by have := dseq_ge n i0; omega
  have htle : Nat.gcd E m ≤ E := Nat.le_of_dvd hEpos (Nat.gcd_dvd_left E m)
  have ht := hm (Nat.gcd E m) (Nat.gcd_dvd_right E m) (le_trans htle hEle)
  have ht2 : Nat.gcd E m % 3 = 2 := by
    rcases ht with h | h
    · exact absurd h hP
    · exact h.2
  have hgn : Nat.gcd E n = Nat.gcd E a * Nat.gcd E m := by
    rw [hn, Nat.Coprime.gcd_mul _ hcop]
  have ha1 := gb_dvd_mod3 a ha ha0 (Nat.gcd E a) (Nat.gcd_dvd_right E a)
  have hmod : Nat.gcd E n % 3 = 2 := by
    rw [hgn, Nat.mul_mod, ha1, ht2]
  refine ⟨i0, ?_, hmod⟩
  obtain ⟨J0, hJ⟩ := visits_n n hodd
  have hiJ : i0 ≤ J0 := by
    by_contra hc
    have h' := hmin J0 (by omega)
    rw [hJ, Nat.gcd_eq_right hmdvd] at h'
    apply hP
    rw [h', Nat.gcd_one_right]
  have hEn : E ≤ n := by
    rw [← hJ, hEdef]
    rcases Nat.eq_or_lt_of_le hiJ with h | h
    · rw [h]
    · exact (pot_dseq_lt n i0 J0 h).le
  rcases Nat.eq_or_lt_of_le hEn with h | h
  · rw [h, Nat.gcd_self] at hmod; omega
  · exact h

theorem gb_prefix2 (n a m q : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hn : n = a * m)
    (hcop : Nat.Coprime a m)
    (ha : ∀ r, r.Prime → r ∣ a → r % 3 = 1)
    (hqm : q ∣ m) (hq1 : 1 < q)
    (hm : ∀ t, t ∣ m → t ≤ a * q → t = 1 ∨ (t.Prime ∧ t % 3 = 2)) :
    ∃ i, (Classical.choose dseq_ex) n i < n ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2 := by
  have hadvd : a ∣ n := ⟨m, hn⟩
  have hmdvd : m ∣ n := ⟨a, by rw [hn]; ring⟩
  have haodd : a % 2 = 1 := pot_dvd_odd a n hodd hadvd
  have hqodd : q % 2 = 1 := pot_dvd_odd q n hodd (dvd_trans hqm hmdvd)
  obtain ⟨J0, hJ⟩ := visits_n a haodd
  obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
  have hK : (Classical.choose dseq_ex) a (k * (J0 + 1) + J0) = a * q := by
    rw [dseq_shift_k a J0 hJ k J0, hJ, hk]; ring
  apply gb_witness n a m (k * (J0 + 1) + J0) hodd h1 hn hcop ha
  · rw [hK]
    intro hg
    have : q ∣ Nat.gcd (a * q) m := Nat.dvd_gcd (dvd_mul_left q a) hqm
    rw [hg] at this
    exact hq1.ne' (Nat.dvd_one.mp this)
  · rw [hK]; exact hm

theorem gb_prefix2_fails (n a m q : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hn : n = a * m)
    (hcop : Nat.Coprime a m)
    (ha : ∀ r, r.Prime → r ∣ a → r % 3 = 1)
    (hqm : q ∣ m) (hq1 : 1 < q)
    (hm : ∀ t, t ∣ m → t ≤ a * q → t = 1 ∨ (t.Prime ∧ t % 3 = 2)) :
    finalB n ≠ n :=
  s1_step1 n hodd h1 (gb_prefix2 n a m q hodd h1 hn hcop ha hqm hq1 hm)

theorem gb_bracket (n D : ℕ) (hD : 1 ≤ D) : ∃ i, (Classical.choose dseq_ex) n i ≤ D ∧ D < (Classical.choose dseq_ex) n (i + 1) := by
  have hex : ∃ k, D < (Classical.choose dseq_ex) n k := ⟨D, by have := dseq_ge n D; omega⟩
  have hk := Nat.find_spec hex
  have hk0 : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hk; simp [dseq_zero, dseq_succ] at hk; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨j, ?_, ?_⟩
  · have := Nat.find_min hex (show j < Nat.find hex by omega)
    omega
  · rw [hj] at hk; exact hk

theorem gb_dvd_low (n0 q v G : ℕ) (hq : q.Prime) (hv : 1 ≤ v) (hqn0 : ¬ q ∣ n0)
    (hG : G ∣ n0 * q ^ v) (hnot : ¬ q ^ v ∣ G) : G ∣ n0 * q ^ (v - 1) := by
  have hcop : Nat.Coprime n0 (q ^ v) :=
    Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqn0))
  have hsplit : Nat.gcd G (n0 * q ^ v) = Nat.gcd G n0 * Nat.gcd G (q ^ v) :=
    Nat.Coprime.gcd_mul G hcop
  rw [Nat.gcd_eq_left hG] at hsplit
  obtain ⟨e, he, hee⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right G (q ^ v))
  have hev : e ≠ v := by
    intro h; apply hnot; rw [← h, ← hee]; exact Nat.gcd_dvd_left _ _
  rw [hsplit, hee]
  exact mul_dvd_mul (Nat.gcd_dvd_right _ _) (pow_dvd_pow q (by omega))

theorem gb_cand (n n0 q v t : ℕ) (hodd : n % 2 = 1) (hq : q.Prime) (hv : 1 ≤ v)
    (hn : n = n0 * q ^ v) (hqn0 : ¬ q ∣ n0) (ht : t % 2 = 1) (htq : t < q)
    (hh : ∀ h, h ∣ n0 → (h * t) % (2 * q) < q) :
    ∃ i, (Classical.choose dseq_ex) n i = n0 * q ^ (v - 1) * t := by
  have hqv : q ^ v = q ^ (v - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  have hn0odd : n0 % 2 = 1 := pot_dvd_odd n0 n hodd ⟨q ^ v, hn⟩
  have hqodd : q % 2 = 1 :=
    pot_dvd_odd q n hodd ⟨n0 * q ^ (v - 1), by rw [hn, hqv]; ring⟩
  have hq0 : 0 < q := hq.pos
  have hpv : 0 < q ^ (v - 1) := pow_pos hq0 _
  have hn00 : 0 < n0 := by omega
  have hDodd : (n0 * q ^ (v - 1) * t) % 2 = 1 := by
    have := pot_dvd_odd (q ^ (v - 1)) n hodd ⟨n0 * q, by rw [hn, hqv]; ring⟩
    simp [Nat.mul_mod, hn0odd, this, ht]
  have hD1 : 1 ≤ n0 * q ^ (v - 1) * t := by
    have ht0 : 0 < t := by omega
    have : 0 < n0 * q ^ (v - 1) * t := by positivity
    omega
  obtain ⟨i, h1, h2⟩ := gb_bracket n _ hD1
  refine ⟨i, ?_⟩
  by_contra hne
  set D := n0 * q ^ (v - 1) * t with hD
  set F := (Classical.choose dseq_ex) n i with hF
  set G := Nat.gcd F n with hGdef
  have hstep : (Classical.choose dseq_ex) n (i + 1) = F + 1 + G := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  have hFodd : F % 2 = 1 := dseq_odd n hodd i
  have hGn : G ∣ n := Nat.gcd_dvd_right _ _
  have hGF : G ∣ F := Nat.gcd_dvd_left _ _
  have hGodd : G % 2 = 1 := pot_dvd_odd G n hodd hGn
  have hlt : F < D := lt_of_le_of_ne h1 hne
  have hup : D < F + G := by omega
  by_cases hqG : q ^ v ∣ G
  · obtain ⟨g, hg⟩ := hqG
    have hgn0 : g ∣ n0 := by
      have : q ^ v * g ∣ q ^ v * n0 := by rw [← hg, mul_comm]; rw [← hn]; exact hGn
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hq0 v) this
    obtain ⟨h, hgh⟩ := hgn0
    obtain ⟨k, hk⟩ := hGF
    have hkodd : k % 2 = 1 := by
      rw [hk] at hFodd
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
      · exfalso; rw [Nat.mul_mod, h0] at hFodd; simp at hFodd
      · exact h0
    have hc : 0 < q ^ (v - 1) * g := by
      have : 0 < g := by
        rcases Nat.eq_zero_or_pos g with h0 | h0
        · rw [h0] at hgh; omega
        · exact h0
      positivity
    have eD : D = (q ^ (v - 1) * g) * (h * t) := by rw [hD, hgh]; ring
    have eF : F = (q ^ (v - 1) * g) * (q * k) := by rw [hk, hg, hqv]; ring
    have eG : G = (q ^ (v - 1) * g) * q := by rw [hg, hqv]; ring
    have hlo : q * k < h * t := by
      rw [eD, eF] at hlt; exact Nat.lt_of_mul_lt_mul_left hlt
    have hhi : h * t < q * k + q := by
      rw [eD, eF, eG, ← mul_add] at hup; exact Nat.lt_of_mul_lt_mul_left hup
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have ek : q * k = 2 * q * j + q := by rw [hj]; ring
    have hmod := hh h ⟨g, by rw [hgh]; ring⟩
    have hx : h * t = (h * t - q * k + q) + 2 * q * j := by omega
    rw [hx, Nat.add_mul_mod_self_left] at hmod
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · have hlow : G ∣ n0 * q ^ (v - 1) := gb_dvd_low n0 q v G hq hv hqn0 (hn ▸ hGn) hqG
    have hGD : G ∣ D := Dvd.dvd.mul_right hlow t
    have hsub : G ∣ D - F := Nat.dvd_sub hGD hGF
    have := Nat.le_of_dvd (by omega) hsub
    omega

theorem gb_cand_hit (n n0 q v t : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hq : q.Prime)
    (hq2 : q % 3 = 2) (hv : 1 ≤ v)
    (hn : n = n0 * q ^ v) (hqn0 : ¬ q ∣ n0) (ht : t % 2 = 1) (htq : t < q)
    (hh : ∀ h, h ∣ n0 → (h * t) % (2 * q) < q) :
    ∃ i, (Classical.choose dseq_ex) n i < n ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2 := by
  obtain ⟨i, hi⟩ := gb_cand n n0 q v t hodd hq hv hn hqn0 ht htq hh
  have hqv : q ^ v = q ^ (v - 1) * q := by
    rw [← pow_succ]; congr 1; omega
  have hnA : n = (n0 * q ^ (v - 1)) * q := by rw [hn, hqv]; ring
  have hA : 0 < n0 * q ^ (v - 1) := by
    rcases Nat.eq_zero_or_pos (n0 * q ^ (v - 1)) with h0 | h0
    · rw [h0] at hnA; omega
    · exact h0
  refine ⟨i, ?_, ?_⟩
  · rw [hi, hnA]; exact Nat.mul_lt_mul_of_pos_left htq hA
  · have hcop : Nat.gcd t q = 1 :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr
        (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega))
    rw [hi, hnA, Nat.gcd_mul_left, hcop, mul_one]
    have hm : ((n0 * q ^ (v - 1)) % 3 * (q % 3)) % 3 = 1 := by
      rw [← Nat.mul_mod, ← hnA]; exact h1
    rw [hq2] at hm
    have : (n0 * q ^ (v - 1)) % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hx : (n0 * q ^ (v - 1)) % 3 <;> omega

theorem gb_cand_fails (n n0 q v t : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hq : q.Prime)
    (hq2 : q % 3 = 2) (hv : 1 ≤ v)
    (hn : n = n0 * q ^ v) (hqn0 : ¬ q ∣ n0) (ht : t % 2 = 1) (htq : t < q)
    (hh : ∀ h, h ∣ n0 → (h * t) % (2 * q) < q) : finalB n ≠ n :=
  s1_step1 n hodd h1 (gb_cand_hit n n0 q v t hodd h1 hq hq2 hv hn hqn0 ht htq hh)

theorem gb_static (n D : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hD : D % 2 = 1) (hDn : D < n)
    (hg : Nat.gcd D n % 3 = 2)
    (hG : ∀ G, G ∣ n → G % 3 = 1 → D % (2 * G) ≤ G) :
    ∃ i, (Classical.choose dseq_ex) n i ≤ D ∧ (Classical.choose dseq_ex) n i < n ∧ Nat.gcd ((Classical.choose dseq_ex) n i) n % 3 = 2 := by
  obtain ⟨i, hle, hup0⟩ := gb_bracket n D (by omega)
  refine ⟨i, hle, by omega, ?_⟩
  set F := (Classical.choose dseq_ex) n i with hF
  set G := Nat.gcd F n with hGdef
  have hstep : (Classical.choose dseq_ex) n (i + 1) = F + 1 + G := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · rw [hGdef, heq]; exact hg
  have hFodd : F % 2 = 1 := dseq_odd n hodd i
  have hGn : G ∣ n := Nat.gcd_dvd_right _ _
  have hGF : G ∣ F := Nat.gcd_dvd_left _ _
  have hGodd : G % 2 = 1 := pot_dvd_odd G n hodd hGn
  have hG3 : G % 3 ≠ 0 := by
    intro h0
    have h3n : 3 ∣ n := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h0) hGn
    omega
  have hcases : G % 3 = 1 ∨ G % 3 = 2 := by omega
  rcases hcases with hG1 | hG2
  · exfalso
    have hmod := hG G hGn hG1
    obtain ⟨k, hk⟩ := hGF
    have hkodd : k % 2 = 1 := by
      rw [hk] at hFodd
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h0
      · exfalso; rw [Nat.mul_mod, h0] at hFodd; simp at hFodd
      · exact h0
    obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    have ek : F = 2 * G * j + G := by rw [hk, hj]; ring
    have hup : D < F + 1 + G := by rw [← hstep]; exact hup0
    have hx : D = (D - F + G) + 2 * G * j := by omega
    rw [hx, Nat.add_mul_mod_self_left] at hmod
    rw [Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · exact hG2

theorem gb_static_fails (n D : ℕ) (hodd : n % 2 = 1) (h1 : n % 3 = 1) (hD : D % 2 = 1) (hDn : D < n)
    (hg : Nat.gcd D n % 3 = 2)
    (hG : ∀ G, G ∣ n → G % 3 = 1 → D % (2 * G) ≤ G) : finalB n ≠ n := by
  obtain ⟨i, _, hi, hgi⟩ := gb_static n D hodd h1 hD hDn hg hG
  exact s1_step1 n hodd h1 ⟨i, hi, hgi⟩

end GA

namespace T3

theorem dseq_small (n : ℕ) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    ∀ j, 2 * j + 1 ≤ n.minFac → (Classical.choose dseq_ex) n j = 2 * j + 1 := by
  intro j
  induction j with
  | zero => intro _; exact dseq_zero _
  | succ j ih =>
    intro hj
    have ihv := ih (by omega)
    have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [ihv] at hds
    have hg : Nat.gcd (2 * j + 1) n = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd (2 * j + 1) n := Nat.gcd_pos_of_pos_left _ (by omega)
      have h2 : 2 ≤ Nat.gcd (2 * j + 1) n := by omega
      have hle := Nat.minFac_le_of_dvd h2 (Nat.gcd_dvd_right _ _)
      have hle2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * j + 1) n)
      omega
    rw [hg] at hds
    omega

theorem no_small_factor (n r : ℕ) (hodd : n % 2 = 1) (hn : 3 ≤ n) (h : finalB n = n)
    (hr : r.Prime) (hrle : r ≤ n.minFac) (hrn : r < n) : ¬ r ∣ 2 * n - 1 := by
  intro hdvd
  have hr2 : r ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have : (2 * n - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hro : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h' | h'
    · exact absurd h' hr2
    · exact h'
  have hr1 := hr.two_le
  set j := (r - 1) / 2
  have hrj : 2 * j + 1 = r := by omega
  have hdj : (Classical.choose dseq_ex) n j = r := by
    rw [← hrj]; exact dseq_small n hodd hn j (by omega)
  have hg := reform n (by omega) h j (by omega)
  rw [hdj, hrj] at hg
  have e : 2 * n + r - 1 = (2 * n - 1) + r := by omega
  have hdiv : r ∣ Nat.gcd (2 * n + r - 1) r :=
    Nat.dvd_gcd (by rw [e]; exact Nat.dvd_add hdvd (dvd_refl r)) (dvd_refl r)
  rw [hg] at hdiv
  exact hr.ne_one (Nat.dvd_one.mp hdiv)

theorem hit_coprime (n : ℕ) (hn : 1 ≤ n) (h : finalB n = n) :
    ∀ j, j + 1 < n - 1 → Nat.gcd (Nat.gcd ((Classical.choose dseq_ex) n j) n) (2 * j + 3) = 1 := by
  intro j hj
  have hr := reform n hn h (j + 1) hj
  have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  have e1 : 2 * n + (Classical.choose dseq_ex) n (j + 1) - 1 = 2 * n + (Classical.choose dseq_ex) n j + Nat.gcd ((Classical.choose dseq_ex) n j) n := by omega
  have e2 : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [e1, e2] at hr
  have hdvd : Nat.gcd ((Classical.choose dseq_ex) n j) n ∣ 2 * n + (Classical.choose dseq_ex) n j + Nat.gcd ((Classical.choose dseq_ex) n j) n :=
    Nat.dvd_add (Nat.dvd_add (Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 2)
      (Nat.gcd_dvd_left _ _)) (dvd_refl _)
  exact Nat.Coprime.coprime_dvd_left hdvd hr

theorem three_dvd (n : ℕ) (hodd : n % 2 = 1) (h3 : 3 ∣ n) (h9 : 9 ≤ n) : finalB n ≠ n := by
  intro h
  have d1 : (Classical.choose dseq_ex) n 1 = 3 := by simp [dseq_zero, dseq_succ]
  have d2 : (Classical.choose dseq_ex) n 2 = 7 := by
    have : (Classical.choose dseq_ex) n 2 = (Classical.choose dseq_ex) n 1 + 1 + Nat.gcd ((Classical.choose dseq_ex) n 1) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [this, d1, Nat.gcd_eq_left h3]
  by_cases h7 : 7 ∣ n
  · have hc := hit_coprime n (by omega) h 2 (by omega)
    rw [d2, Nat.gcd_eq_left h7] at hc
    norm_num at hc
  · have hp7 : Nat.Prime 7 := by norm_num
    have hg7 : Nat.gcd 7 n = 1 := (Nat.Prime.coprime_iff_not_dvd hp7).mpr h7
    have d3 : (Classical.choose dseq_ex) n 3 = 9 := by
      have : (Classical.choose dseq_ex) n 3 = (Classical.choose dseq_ex) n 2 + 1 + Nat.gcd ((Classical.choose dseq_ex) n 2) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
      rw [this, d2, hg7]
    have hc := hit_coprime n (by omega) h 3 (by omega)
    rw [d3] at hc
    have h3g : 3 ∣ Nat.gcd (Nat.gcd 9 n) (2 * 3 + 3) :=
      Nat.dvd_gcd (Nat.dvd_gcd (by norm_num) h3) (by norm_num)
    rw [hc] at h3g
    omega

end T3

namespace F5

theorem dseq_small (n : ℕ) (hodd : n % 2 = 1) (hn : 3 ≤ n) :
    ∀ j, 2 * j + 1 ≤ n.minFac → (Classical.choose dseq_ex) n j = 2 * j + 1 := by
  intro j
  induction j with
  | zero => intro _; exact dseq_zero _
  | succ j ih =>
    intro hj
    have ihv := ih (by omega)
    have hds : (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
    rw [ihv] at hds
    have hg : Nat.gcd (2 * j + 1) n = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd (2 * j + 1) n := Nat.gcd_pos_of_pos_left _ (by omega)
      have h2 : 2 ≤ Nat.gcd (2 * j + 1) n := by omega
      have hle := Nat.minFac_le_of_dvd h2 (Nat.gcd_dvd_right _ _)
      have hle2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * j + 1) n)
      omega
    rw [hg] at hds
    omega

theorem no_small_factor (n r : ℕ) (hodd : n % 2 = 1) (hn : 3 ≤ n) (h : finalB n = n)
    (hr : r.Prime) (hrle : r ≤ n.minFac) (hrn : r < n) : ¬ r ∣ 2 * n - 1 := by
  intro hdvd
  have hr2 : r ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have : (2 * n - 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hro : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h' | h'
    · exact absurd h' hr2
    · exact h'
  have hr1 := hr.two_le
  set j := (r - 1) / 2
  have hrj : 2 * j + 1 = r := by omega
  have hdj : (Classical.choose dseq_ex) n j = r := by
    rw [← hrj]; exact dseq_small n hodd hn j (by omega)
  have hg := reform n (by omega) h j (by omega)
  rw [hdj, hrj] at hg
  have e : 2 * n + r - 1 = (2 * n - 1) + r := by omega
  have hdiv : r ∣ Nat.gcd (2 * n + r - 1) r :=
    Nat.dvd_gcd (by rw [e]; exact Nat.dvd_add hdvd (dvd_refl r)) (dvd_refl r)
  rw [hg] at hdiv
  exact hr.ne_one (Nat.dvd_one.mp hdiv)

theorem five_step (n j d g : ℕ) (hd : (Classical.choose dseq_ex) n j = d) (hg : Nat.gcd d n = g) :
    (Classical.choose dseq_ex) n (j + 1) = d + 1 + g := by
  rw [show (Classical.choose dseq_ex) n (j + 1) = (Classical.choose dseq_ex) n j + 1 + Nat.gcd ((Classical.choose dseq_ex) n j) n from dseq_succ _ _, hd, hg]

theorem five_test (n j d p : ℕ) (hn : 25 ≤ n) (h : finalB n = n) (hj : j ≤ 12)
    (hd : (Classical.choose dseq_ex) n j = d) (hp : 2 ≤ p) (h1 : p ∣ 2 * n + d - 1) (h2 : p ∣ 2 * j + 1) : False := by
  have hg := reform n (by omega) h j (by omega)
  rw [hd] at hg
  have hdv := Nat.dvd_gcd h1 h2
  rw [hg] at hdv
  have := Nat.le_of_dvd one_pos hdv
  omega

theorem five_m3 (n c : ℕ) (hm : n % 3 = 1) (hc : c % 3 = 2) : 3 ∣ 2 * n + c - 1 := by
  omega

theorem five_m5 (n c : ℕ) (hm : 5 ∣ n) (hc : c % 5 = 1) : 5 ∣ 2 * n + c - 1 := by
  omega

theorem five_gcd_prime (n p : ℕ) (hp : p.Prime) (h : ¬ p ∣ n) : Nat.gcd p n = 1 :=
  (Nat.Prime.coprime_iff_not_dvd hp).mpr h

theorem five_dvd (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : 5 ∣ n) (h25 : 25 ≤ n) :
    finalB n ≠ n := by
  intro hf
  have c3 : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3
  have d0 : (Classical.choose dseq_ex) n 0 = 1 := by first | rfl | exact dseq_zero _ | exact dseq_succ _ _ | exact s1_N2_zero _ | exact s1_N2_succ _ _ | rw [f_def] | simp only [f_def]
  have d1 : (Classical.choose dseq_ex) n 1 = 3 := five_step n 0 1 1 d0 (Nat.gcd_one_left n)
  have hmod : n % 3 = 1 := by
    by_contra hm
    exact five_test n 1 3 3 h25 hf (by norm_num) d1 (by norm_num) (by omega) (by norm_num)
  have d2 : (Classical.choose dseq_ex) n 2 = 5 := five_step n 1 3 1 d1 c3
  have d3 : (Classical.choose dseq_ex) n 3 = 11 := five_step n 2 5 5 d2 (Nat.gcd_eq_left h5)
  by_cases h11 : 11 ∣ n
  · have d4 : (Classical.choose dseq_ex) n 4 = 23 := five_step n 3 11 11 d3 (Nat.gcd_eq_left h11)
    exact five_test n 4 23 3 h25 hf (by norm_num) d4 (by norm_num) (five_m3 n _ hmod (by norm_num)) (by norm_num)
  have d4 : (Classical.choose dseq_ex) n 4 = 13 := five_step n 3 11 1 d3 (five_gcd_prime n 11 (by norm_num) h11)
  by_cases h13 : 13 ∣ n
  · have d5 : (Classical.choose dseq_ex) n 5 = 27 := five_step n 4 13 13 d4 (Nat.gcd_eq_left h13)
    have g27 : Nat.gcd 27 n = 1 := by
      rw [show (27 : ℕ) = 3 * 9 from rfl, Nat.Coprime.gcd_mul_left_cancel 9 c3,
        show (9 : ℕ) = 3 * 3 from rfl, Nat.Coprime.gcd_mul_left_cancel 3 c3]
      exact c3
    have d6 : (Classical.choose dseq_ex) n 6 = 29 := five_step n 5 27 1 d5 g27
    by_cases h29 : 29 ∣ n
    · have d7 : (Classical.choose dseq_ex) n 7 = 59 := five_step n 6 29 29 d6 (Nat.gcd_eq_left h29)
      exact five_test n 7 59 3 h25 hf (by norm_num) d7 (by norm_num) (five_m3 n _ hmod (by norm_num)) (by norm_num)
    · have d7 : (Classical.choose dseq_ex) n 7 = 31 := five_step n 6 29 1 d6 (five_gcd_prime n 29 (by norm_num) h29)
      exact five_test n 7 31 5 h25 hf (by norm_num) d7 (by norm_num) (five_m5 n _ h5 (by norm_num)) (by norm_num)
  have d5 : (Classical.choose dseq_ex) n 5 = 15 := five_step n 4 13 1 d4 (five_gcd_prime n 13 (by norm_num) h13)
  have g15 : Nat.gcd 15 n = 5 := by
    rw [show (15 : ℕ) = 3 * 5 from rfl, Nat.Coprime.gcd_mul_left_cancel 5 c3]
    exact Nat.gcd_eq_left h5
  have d6 : (Classical.choose dseq_ex) n 6 = 21 := five_step n 5 15 5 d5 g15
  by_cases h7 : 7 ∣ n
  · have g21 : Nat.gcd 21 n = 7 := by
      rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.Coprime.gcd_mul_left_cancel 7 c3]
      exact Nat.gcd_eq_left h7
    have d7 : (Classical.choose dseq_ex) n 7 = 29 := five_step n 6 21 7 d6 g21
    exact five_test n 7 29 3 h25 hf (by norm_num) d7 (by norm_num) (five_m3 n _ hmod (by norm_num)) (by norm_num)
  · have g21 : Nat.gcd 21 n = 1 := by
      rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.Coprime.gcd_mul_left_cancel 7 c3]
      exact five_gcd_prime n 7 (by norm_num) h7
    have d7 : (Classical.choose dseq_ex) n 7 = 23 := five_step n 6 21 1 d6 g21
    exact five_test n 7 23 3 h25 hf (by norm_num) d7 (by norm_num) (five_m3 n _ hmod (by norm_num)) (by norm_num)

end F5

namespace PP

theorem dseq_mod (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a) :
    ∀ j, (Classical.choose dseq_ex) (p ^ a) j % p = (1 + 2 * (j % ((p + 1) / 2))) % p := by
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · have := hp.two_le
      obtain ⟨k, hk⟩ := h
      omega
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hh2 : (p + 1) / 2 = h := by omega
  rw [hh2]
  have hpos : 0 < p := by omega
  intro j
  induction j with
  | zero => simp [dseq_zero, dseq_succ]
  | succ j ih =>
    simp only [dseq_zero, dseq_succ]
    set d := (Classical.choose dseq_ex) (p ^ a) j with hd
    have hdm : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
    have hs : j % h < h := Nat.mod_lt _ (by omega)
    have hsucc : (j + 1) % h = (j % h + 1) % h := by
      rw [Nat.add_mod, Nat.one_mod_eq_one.mpr (by omega)]
    by_cases hlt : j % h + 1 < h
    · rw [hsucc, Nat.mod_eq_of_lt hlt]
      have hr : d % p = 1 + 2 * (j % h) := by
        rw [ih]; exact Nat.mod_eq_of_lt (by omega)
      have hnd : ¬ p ∣ d := by
        intro hdv
        rw [Nat.dvd_iff_mod_eq_zero] at hdv
        omega
      have hcop : Nat.Coprime d p := by
        rw [Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd
      have hg : Nat.gcd d (p ^ a) = 1 := Nat.Coprime.pow_right a hcop
      rw [hg]
      generalize hk : d / p = k at hdm
      generalize hs' : j % h = s at hr hlt
      rw [hdm, hr]
      have : p * k + (1 + 2 * s) + 1 + 1 = (1 + 2 * (s + 1)) + p * k := by ring
      rw [this, Nat.add_mul_mod_self_left]
    · have hs1 : j % h + 1 = h := by omega
      rw [hsucc, hs1, Nat.mod_self]
      have hr : d % p = 0 := by
        rw [ih, show 1 + 2 * (j % h) = p by omega, Nat.mod_self]
      have hpd : p ∣ d := Nat.dvd_of_mod_eq_zero hr
      have hpg : p ∣ Nat.gcd d (p ^ a) :=
        Nat.dvd_gcd hpd (dvd_pow_self p (by omega))
      obtain ⟨x, hx⟩ := hpd
      obtain ⟨y, hy⟩ := hpg
      rw [hy, hx]
      have : p * x + 1 + p * y = 1 + 2 * 0 + p * (x + y) := by ring
      rw [this, Nat.add_mul_mod_self_left]

theorem prime_power_fails (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a) :
    (p ^ 2 - 1) / 2 < p ^ a - 1 ∧
    Nat.gcd (2 * p ^ a + (Classical.choose dseq_ex) (p ^ a) ((p ^ 2 - 1) / 2) - 1) (2 * ((p ^ 2 - 1) / 2) + 1) ≠ 1 := by
  have hA := dseq_mod p a hp hp2 (by omega)
  have hp3 : 3 ≤ p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h hp2
    · have := hp.two_le
      obtain ⟨k, hk⟩ := h
      omega
  obtain ⟨h, hh⟩ : ∃ h, p + 1 = 2 * h := by
    rcases hp.eq_two_or_odd' with h | ⟨k, hk⟩
    · exact absurd h hp2
    · exact ⟨k + 1, by omega⟩
  have hh2 : (p + 1) / 2 = h := by omega
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hsq : p ^ 2 = 2 * (q * h) + 1 := by
    have : q * (q + 2) = 2 * (q * h) := by
      rw [show q + 2 = 2 * h by omega]; ring
    rw [hq]; nlinarith
  have hj0 : (p ^ 2 - 1) / 2 = q * h := by
    rw [hsq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
  have hmod : (q * h) % h = 0 := Nat.mul_mod_left q h
  have hpow : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hqh : 4 ≤ q * h := by nlinarith
  rw [hj0]
  constructor
  · generalize p ^ a = A at hpow
    generalize p ^ 2 = B at hsq hpow
    omega
  · have hd := hA (q * h)
    rw [hh2, hmod] at hd
    have h1 : (1 + 2 * 0) % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1] at hd
    set d := (Classical.choose dseq_ex) (p ^ a) (q * h)
    have hdm : d = p * (d / p) + d % p := (Nat.div_add_mod d p).symm
    rw [hd] at hdm
    generalize d / p = K at hdm
    have hdiv1 : p ∣ 2 * p ^ a + d - 1 := by
      have e : 2 * p ^ a + d - 1 = p * (2 * p ^ (a - 1) + K) := by
        have : p ^ a = p * p ^ (a - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hdm, this]
        generalize p ^ (a - 1) = C
        rw [← Nat.add_assoc, Nat.add_sub_cancel]
        ring
      rw [e]; exact dvd_mul_right _ _
    have hdiv2 : p ∣ 2 * (q * h) + 1 := by
      rw [← hsq]; exact dvd_pow_self p (by norm_num)
    intro hg
    have := Nat.dvd_gcd hdiv1 hdiv2
    rw [hg] at this
    have := Nat.le_of_dvd one_pos this
    omega

end PP

theorem gcd_ne_one_of_three (a b : ℕ) (ha : 3 ∣ a) (hb : 3 ∣ b) : Nat.gcd a b ≠ 1 := by
  intro h
  have hd := Nat.dvd_gcd ha hb
  rw [h] at hd
  omega

theorem mod3_two (n : ℕ) (hn : 5 ≤ n) (h2 : n % 3 = 2) : finalB n ≠ n := by
  intro h
  have hg := reform n (by omega) h 1 (by omega)
  have hd1 : (Classical.choose dseq_ex) n 1 = 3 := by
    rw [dseq_succ n 0]
    simp [dseq_zero, dseq_succ]
  rw [hd1] at hg
  exact gcd_ne_one_of_three _ _ (by omega) (by norm_num) hg

theorem x_prime_power (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 2 ≤ a) : finalB (p ^ a) ≠ p ^ a := by
  intro h
  obtain ⟨hlt, hne⟩ := PP.prime_power_fails p a hp hp2 ha
  exact hne (reform (p ^ a) (pow_pos hp.pos a) h _ hlt)

def H1 : Prop := ∀ n : ℕ, n % 2 = 1 → n % 3 = 1 → ¬ 5 ∣ n → n.minFac % 3 = 1 →
  (∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2) →
  (∀ D, D % 2 = 1 → D < n → Nat.gcd D n % 3 = 2 → ∃ G, G ∣ n ∧ G % 3 = 1 ∧ G < D % (2 * G)) →
  ∃ i, (fun d => d + 1 + Nat.gcd d n)^[i] 1 < n ∧
    Nat.gcd ((fun d => d + 1 + Nat.gcd d n)^[i] 1) n % 3 = 2

def H2 : Prop := ∀ n : ℕ, n % 2 = 1 → 1 < n → ¬ n.Prime → ¬ IsPrimePow n →
  (∀ q, q.Prime → q ∣ n → q % 3 = 1) → finalB n ≠ n

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1.H2 := by
  intro h1 h2 k hk hk1 hfin
  by_contra hp
  by_cases h3 : 3 ∣ k
  · have h9 : 9 ≤ k := by
      obtain ⟨m, rfl⟩ := h3
      have : m ≠ 1 := by rintro rfl; exact hp (by norm_num)
      omega
    exact T3.three_dvd k hk h3 h9 hfin
  have hm : k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hm with hm | hm
  swap
  · exact mod3_two k (by omega) hm hfin
  by_cases h5 : 5 ∣ k
  · have h25 : 25 ≤ k := by
      obtain ⟨m, rfl⟩ := h5
      have : m ≠ 1 := by rintro rfl; exact hp (by norm_num)
      omega
    exact F5.five_dvd k hk h3 h5 h25 hfin
  have hpr : ∀ q, q.Prime → q ∣ k → q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq1 hq2
    have h0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have e := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq1).mp h3q
      exact h3 (e ▸ hq2)
    omega
  by_cases hq : ∃ q, q.Prime ∧ q ∣ k ∧ q % 3 = 2
  · have hmf := hpr k.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd k)
    rcases hmf with hmf | hmf
    swap
    · exact GA.s1_minfac k hk hm (by omega) hp hmf hfin
    by_cases hS : ∃ D, D % 2 = 1 ∧ D < k ∧ Nat.gcd D k % 3 = 2 ∧
        ∀ G, G ∣ k → G % 3 = 1 → D % (2 * G) ≤ G
    · obtain ⟨D, a, b, c, d⟩ := hS
      exact GA.gb_static_fails k D hk hm a b c d hfin
    · obtain ⟨i, hi1, hi2⟩ := h1 k hk hm h5 hmf hq (by
        intro D a b c
        by_contra hc
        exact hS ⟨D, a, b, c, fun G g1 g2 => by
          by_contra hh
          exact hc ⟨G, g1, g2, by omega⟩⟩)
      exact GA.s1_step1 k hk hm ⟨i, by rw [dseq_iter]; exact hi1, by rw [dseq_iter]; exact hi2⟩ hfin
  · have hall : ∀ q, q.Prime → q ∣ k → q % 3 = 1 := by
      intro q hq1 hq2
      rcases hpr q hq1 hq2 with h | h
      · exact h
      · exact absurd ⟨q, hq1, hq2, h⟩ hq
    by_cases hpp : IsPrimePow k
    · obtain ⟨p, a, hp', ha, rfl⟩ := (isPrimePow_nat_iff k).mp hpp
      have ha2 : 2 ≤ a := by
        rcases Nat.lt_or_ge a 2 with h | h
        · have : a = 1 := by omega
          subst this
          exact absurd (by simpa using hp') hp
        · exact h
      have hp2 : p ≠ 2 := by
        rintro rfl
        have : (2 ^ a) % 2 = 0 := by
          obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
          rw [pow_succ]; omega
        omega
      exact x_prime_power p a hp' hp2 ha2 hfin
    · exact h2 k hk (by omega) hp hpp hall hfin

end OMA.R_mo_487119_R1_H2_R1_H2_R1
