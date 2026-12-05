import OMAStatements.S_arxiv_2011_07386

-- Credit: @JohannesDav
namespace OMA.R_arxiv_2011_07386_R1
open OMA.S_arxiv_2011_07386

private theorem coordStep {u v k : ℤ} (hk : 0 ≤ k) (h : u^2+v^2 ≤ k^2) :
    -k ≤ u ∧ u ≤ k := by
  constructor <;> by_contra! hh <;> nlinarith [sq_nonneg v]

private theorem walkBound {s : ℕ → ℤ√2} {k : ℕ}
    (hs : ∀ n, dist2 (s (n+1)) (s n) ≤ (k:ℤ)^2) (n l : ℕ) :
    dist2 (s (n+l)) (s n) ≤ ((2*k*l : ℕ) : ℤ)^2 := by
  have step (i : ℕ) := hs i
  unfold dist2 at step ⊢
  have coord (f : ℤ√2 → ℤ)
      (hf : ∀ i, -(k:ℤ) ≤ f (s (i+1)) - f (s i) ∧ f (s (i+1))-f (s i) ≤ k) (j : ℕ) :
      -((k:ℤ)*j) ≤ f (s (n+j))-f (s n) ∧ f (s (n+j))-f (s n) ≤ (k:ℤ)*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have H := hf (n+j)
      push_cast
      rw [mul_add]
      simp only [Nat.add_assoc] at H
      constructor <;> linarith
  have x := coord Zsqrtd.re (fun i => coordStep (by positivity) (step i)) l
  have y := coord Zsqrtd.im (fun i => coordStep (by positivity) (by simpa [add_comm] using step i)) l
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr x.2) (sub_nonneg.mpr x.1),
    mul_nonneg (sub_nonneg.mpr y.2) (sub_nonneg.mpr y.1), sq_nonneg ((k:ℤ)*l)]

/-- A finite periodic sieve must hit every sufficiently long simple walk.
The integer root in each pair specifies one of the two split residue maps. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ (P : Finset (ℕ × ℤ)) (L : ℕ),
    (∀ e ∈ P, e.1.Prime ∧ (e.1 : ℤ) ∣ e.2^2 - 2) ∧
    ∀ s : ℕ → ℤ√2, Function.Injective s →
      (∀ n, dist2 (s (n+1)) (s n) ≤ (k:ℤ)^2) →
      ∃ n ≤ L, ∃ e ∈ P, (e.1 : ℤ) ∣ (s n).re + e.2*(s n).im

/-- A prime in a split residue kernel has bounded absolute algebraic norm. -/
def H2 : Prop :=
  ∀ (z : ℤ√2) (p : ℕ) (r : ℤ), Prime z → p.Prime →
    (p : ℤ) ∣ r^2-2 → (p : ℤ) ∣ z.re + r*z.im → z.norm.natAbs ≤ p^2

/-- For bounded algebraic norms there are only finitely many distinct close pairs. -/
def H3 : Prop :=
  ∀ H M : ℕ, {z : ℤ√2 | z.norm.natAbs ≤ H ∧ ∃ w : ℤ√2, w ≠ z ∧
    w.norm.natAbs ≤ H ∧ dist2 w z ≤ (M:ℤ)^2}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2011_07386.main := by
  classical
  intro sieve normBound close k
  rintro ⟨s, hinj, hp, hs⟩
  obtain ⟨P,L,hP,hit⟩ := sieve k
  let H := ∑ e ∈ P, e.1^2
  have frequent (t : ℕ) : ∃ n ≤ L, (s (t+n)).norm.natAbs ≤ H := by
    obtain ⟨n,hn,e,he,hd⟩ := hit (fun j => s (t+j))
      (fun _ _ h => Nat.add_left_cancel (hinj h)) (fun j => by simpa [Nat.add_assoc] using hs (t+j))
    exact ⟨n,hn,(normBound _ _ _ (hp _) (hP _ he).1 (hP _ he).2 hd).trans
      (Finset.single_le_sum (f := fun e : ℕ × ℤ => e.1^2) (fun _ _ => Nat.zero_le _) he)⟩
  let M := 2*k*(2*L+1)
  have hf := (close H M).preimage hinj.injOn
  obtain ⟨B,hB⟩ := hf.bddAbove
  obtain ⟨i,hi,zi⟩ := frequent (B+1)
  obtain ⟨j,hj,zj⟩ := frequent (B+1+i+1)
  have bd := walkBound hs (B+1+i) (1+j)
  have leM : 2*k*(1+j) ≤ M := Nat.mul_le_mul_left _ (by dsimp [M] at *; omega)
  have mem : (B+1+i) ∈ s ⁻¹' {z : ℤ√2 | z.norm.natAbs ≤ H ∧ ∃ w : ℤ√2, w ≠ z ∧
      w.norm.natAbs ≤ H ∧ dist2 w z ≤ (M:ℤ)^2} := by
    refine ⟨zi, s (B+1+i+1+j), fun h => ?_, zj, ?_⟩
    · have := hinj h; omega
    · simpa [Nat.add_assoc] using bd.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast leM) 2)
  have := hB mem
  omega
end OMA.R_arxiv_2011_07386_R1
