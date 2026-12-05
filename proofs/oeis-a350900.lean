import OMAStatements.S_oeis_a350900
import Mathlib
open OMA.S_oeis_a350900

/-!
Werner Schulte posed the identities in OEIS A350900 (https://oeis.org/A350900).
The Lean statement is by @sturdy4days in
https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/8272.
We count the fibers of gcd on a full residue system and express the result
as an iterated Dirichlet convolution.
-/

open Finset ArithmeticFunction OMA.S_oeis_a350900
open scoped ArithmeticFunction.zeta


private theorem p1 (n : ℕ) (F : ℕ → ℂ) (h : F n = F 0) :
    ∑ i ∈ Icc 1 n, F i = ∑ i ∈ range n, F i := by
  have hi : insert 0 (Icc 1 n) = range (n + 1) := by ext; simp; omega
  have hr : insert n (range n) = range (n + 1) := by ext; simp; omega
  have he := congrArg (fun s : Finset ℕ => ∑ i ∈ s, F i) (hi.trans hr.symm)
  rw [sum_insert (by simp), sum_insert (by simp), h] at he
  exact add_left_cancel he

private theorem p2 (n : ℕ) (hn : n ≠ 0) (F : ℕ → ℂ) :
    ∑ j ∈ range n, F (n.gcd j) =
      ∑ d ∈ n.divisors, ((n / d).totient : ℂ) * F d := by
  have hmap (j : ℕ) (_ : j ∈ range n) : n.gcd j ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n j, hn⟩
  rw [← sum_fiberwise_of_maps_to' hmap F]
  exact sum_congr rfl fun d hd => by
    rw [sum_const, nsmul_eq_mul, Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]

private theorem p3 (g q : ℕ) (F : ℕ → ℂ) :
    ∑ k ∈ range (q * g), F (g.gcd k) = (q : ℂ) * ∑ k ∈ range g, F (g.gcd k) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    exact sum_congr rfl fun k _ => by simp [Nat.add_comm (q * g) k]

private def p4 (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun d => f d * (d.totient : ℂ), by simp⟩

private theorem p5 (F G : ArithmeticFunction ℂ) (n : ℕ) :
    (F * G) n = ∑ d ∈ n.divisors, F d * G (n / d) := by
  rw [ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal (fun d e => F d * G e)

private theorem p6 (f : ℕ → ℂ) (n g : ℕ) (hg : 0 < g) (hgn : g ∣ n) :
    ∑ k ∈ Icc 1 n, f (g / g.gcd k) = ((n / g : ℕ) : ℂ) * (p4 f * ζ) g := by
  rw [p1 n (fun k => f (g / g.gcd k)) (by simp [Nat.gcd_eq_left hgn])]
  have hb := p3 g (n / g) (fun d => f (g / d))
  rw [Nat.div_mul_cancel hgn] at hb
  rw [hb, p2 g hg.ne' (fun d => f (g / d)),
    Nat.sum_div_divisors g (fun d => (d.totient : ℂ) * f d), coe_mul_zeta_apply]
  congr 1
  exact sum_congr rfl fun d _ => by simp [p4, mul_comm]

private theorem p7 (f : ℕ → ℂ) (n : ℕ) :
    weightedRowSum f n = (p4 f * (ζ * p4 (fun d => (d : ℂ)))) n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [weightedRowSum]
  let F (g : ℕ) := ∑ k ∈ Icc 1 n, f (g / g.gcd k)
  calc
    weightedRowSum f n = ∑ i ∈ Icc 1 n, F (n.gcd i) := by
      unfold weightedRowSum F
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      have hgcd : (i.gcd k).gcd n = (n.gcd i).gcd k := by
        rw [Nat.gcd_assoc, Nat.gcd_comm k n, ← Nat.gcd_assoc, Nat.gcd_comm i n]
      rw [hgcd, Nat.gcd_comm i n]
    _ = ∑ i ∈ range n, F (n.gcd i) :=
      p1 n (fun i => F (n.gcd i)) (by simp)
    _ = ∑ g ∈ n.divisors, ((n / g).totient : ℂ) * F g := p2 n hn.ne' F
    _ = ((p4 f * ζ) * p4 (fun d => (d : ℂ))) n := by
      rw [p5]
      refine sum_congr rfl fun g hg => ?_
      dsimp only [F]
      rw [p6 f n g (Nat.pos_of_mem_divisors hg) (Nat.dvd_of_mem_divisors hg)]
      simp [p4]
      ring
    _ = (p4 f * (ζ * p4 (fun d => (d : ℂ)))) n := by rw [mul_assoc]

private theorem p8 (n : ℕ) :
    (ζ * p4 (fun d => (d : ℂ))) n = (orderSum n : ℂ) := by
  rw [coe_zeta_mul_apply]
  simp [orderSum, p4]

private theorem p9 (f : ℕ → ℂ) (n : ℕ) :
    weightedRowSum f n =
      ∑ d ∈ n.divisors, f d * (d.totient : ℂ) * (orderSum (n / d) : ℂ) := by
  rw [p7, p5]
  exact sum_congr rfl fun d _ => by rw [p8]; rfl

private theorem p10 (f : ℕ → ℂ)
    (hf : IsMultiplicative f) :
    (p4 f).IsMultiplicative := by
  refine ⟨by simp [p4, hf.1], ?_⟩
  intro m n hcop
  change f (m * n) * ((m * n).totient : ℂ) =
    (f m * (m.totient : ℂ)) * (f n * (n.totient : ℂ))
  rw [hf.2 m n hcop, Nat.totient_mul hcop, Nat.cast_mul]
  ring

private theorem p11 (d : ℕ) (hd : 0 < d) :
    (d ^ 2).totient = d * d.totient := by
  have h := Nat.totient_gcd_mul_totient_mul d d
  rw [Nat.gcd_self, ← pow_two] at h
  exact Nat.mul_left_cancel (Nat.totient_pos.mpr hd) (h.trans (by ring))



theorem OMA.solution : type_of% @OMA.S_oeis_a350900.main := by
  refine ⟨fun f n _ => p9 f n, ?_, ?_⟩
  · intro f hf
    have hid : IsMultiplicative (fun d => (d : ℂ)) :=
      ⟨Nat.cast_one, fun a b _ => Nat.cast_mul a b⟩
    have hζ : (↑ζ : ArithmeticFunction ℂ).IsMultiplicative :=
      isMultiplicative_zeta.natCast
    have hm := (p10 f hf).mul
      (hζ.mul (p10 _ hid))
    rw [funext (p7 f)]
    exact hm
  · intro n _
    rw [p9]
    refine sum_congr rfl fun d hd => ?_
    rw [p11 d (Nat.pos_of_mem_divisors hd), Nat.cast_mul]
