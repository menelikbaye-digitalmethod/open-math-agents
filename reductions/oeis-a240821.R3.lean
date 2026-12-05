import OMAStatements.S_oeis_a240821

/-!
Mortality intervals for the identity-seeded Hofstadter–Huber recursion, OEIS A240821.
Earlier work in PR #151236 proves the 4k survival family and prime-to-scale reduction,
including mortality on the line n=3k. PR #168935 excludes a region next to n=k.
Here the finite lists of affine recurrence evaluations exclude two-dimensional regions
of parameters. Each call to evalRow checks both parent indices and the two resulting values.
For example, below 3k the trace forces f(2n+5k+1)=4n+k. At t=2n+6k+1 this
violates f(t-k)<t as soon as 2n>5k. Above 3k the witness index changes.
-/
namespace HofstadterMortality

open OMA.S_oeis_a240821

/-- Extend a proposed infinite trajectory to integers to describe a finite collection of indices affine in both parameters. -/
private theorem extendTrajectory {n k : ℕ} (hk : k ≤ n) (h : Immortal n k) :
    ∃ F : ℤ → ℤ, (∀ i : ℤ, 1 ≤ i → i ≤ n → F i = i) ∧
      (∀ i : ℤ, n < i → F (i-k) < i ∧ F (i-n) < i ∧ F i = F (i-F (i-k)) + F (i-F (i-n))) := by
  obtain ⟨f, init, step⟩ := h
  let F (i : ℤ) : ℤ := f i.toNat
  refine ⟨F, ?_, ?_⟩
  · intro i lo hi
    have eq := init i.toNat (by omega) (by omega)
    dsimp [F]
    omega
  · intro i hi
    have q := step i.toNat (by omega)
    obtain ⟨x,y,z⟩ := q
    have p : (i - (k:ℤ)).toNat = i.toNat - k := by omega
    have r : (i - (n:ℤ)).toNat = i.toNat - n := by omega
    dsimp [F]
    rw [p,r]
    have a : (i - (f (i.toNat - k) : ℤ)).toNat = i.toNat - f (i.toNat-k) := by omega
    have b : (i - (f (i.toNat - n) : ℤ)).toNat = i.toNat - f (i.toNat-n) := by omega
    rw [a,b,z]
    omega


private theorem evalRow {N K : ℤ} {F : ℤ → ℤ}
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N)))
    {i a b x y c d u v w : ℤ} (hi : N < i) (ha : F a = x) (hb : F b = y)
    (hc : F c = u) (hd : F d = v) (e1 : i-K=a) (e2 : i-N=b) (e3 : i-x=c)
    (e4 : i-y=d) (e5 : u+v=w) : F i = w := by
  have eq := (step i hi).2.2
  rw [e1,e2,ha,hb,e3,e4,hc,hd,e5] at eq
  exact eq

set_option maxHeartbeats 3500000 in
/-- The trace forces an illegal parent index in this range of parameters. -/
private theorem aboveTwo (N K : ℤ) (a : 2*K+2 ≤ N) (b : 2*N ≤ 5*K) (hk : 3 ≤ K)
    (F : ℤ → ℤ) (init : ∀ i, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N))) : False := by
  have h0 : F (2*N - 3*K + 1) = (2*N - 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h1 : F (N - 2*K + 1) = (N - 2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h2 : F (K) = (K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h3 : F (N) = (N) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h4 : F (2*N - 2*K + 1) = (N + K) := evalRow (i := (2*N - 2*K + 1)) step (by clear * - a b hk; omega) h0 h1 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h5 : F (N - K + 1) = (N - K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h6 : F (2*N - K + 1) = (2*N - 2*K + 1) := evalRow (i := (2*N - K + 1)) step (by clear * - a b hk; omega) h4 h5 h1 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h7 : F (1) = (1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h8 : F (N + 1) = (N + K) := evalRow (i := (N + 1)) step (by clear * - a b hk; omega) h5 h7 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h9 : F (2*K) = (2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h10 : F (2*N + 1) = (N + K + 1) := evalRow (i := (2*N + 1)) step (by clear * - a b hk; omega) h6 h8 h9 h5 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h11 : F (K + 1) = (K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h12 : F (N + K + 1) = (N + 1) := evalRow (i := (N + K + 1)) step (by clear * - a b hk; omega) h8 h11 h7 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h13 : F (N + K) = (N + K) := evalRow (i := (N + K)) step (by clear * - a b hk; omega) h3 h2 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h14 : F (2*N + K + 1) = (2*N + K) := evalRow (i := (2*N + K + 1)) step (by clear * - a b hk; omega) h10 h12 h3 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h15 : F (2*K + 1) = (2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h16 : F (N + 2*K + 1) = (N + 2*K) := evalRow (i := (N + 2*K + 1)) step (by clear * - a b hk; omega) h12 h15 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h17 : F (2*N + 2*K + 1) = (N + 2*K + 1) := evalRow (i := (2*N + 2*K + 1)) step (by clear * - a b hk; omega) h14 h16 h11 h8 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h18 : F (-N + 3*K + 1) = (-N + 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h19 : F (3*K + 1) = (N + K) := evalRow (i := (3*K + 1)) step (by clear * - a b hk; omega) h15 h18 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h20 : F (N + 3*K + 1) = (3*K + 2) := evalRow (i := (N + 3*K + 1)) step (by clear * - a b hk; omega) h16 h19 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h21 : F (2*N - 3*K - 1) = (2*N - 3*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h22 : F (N - 2*K - 1) = (N - 2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h23 : F (2*N - 2*K - 1) = (N + K) := evalRow (i := (2*N - 2*K - 1)) step (by clear * - a b hk; omega) h21 h22 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h24 : F (N - K - 1) = (N - K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h25 : F (2*N - K - 1) = (2*N - 2*K - 1) := evalRow (i := (2*N - K - 1)) step (by clear * - a b hk; omega) h23 h24 h22 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h26 : F (N - 1) = (N - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h27 : F (2*N - 1) = (N + 2*K) := evalRow (i := (2*N - 1)) step (by clear * - a b hk; omega) h25 h26 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h28 : F (2*N + 3*K + 1) = (2*N + 3*K) := evalRow (i := (2*N + 3*K + 1)) step (by clear * - a b hk; omega) h17 h20 h13 h27 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h29 : F (-N + 4*K + 1) = (-N + 4*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h30 : F (4*K + 1) = (3*K + 1) := evalRow (i := (4*K + 1)) step (by clear * - a b hk; omega) h19 h29 h18 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h31 : F (K - 1) = (K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h32 : F (N + K - 1) = (N + K) := evalRow (i := (N + K - 1)) step (by clear * - a b hk; omega) h26 h31 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h33 : F (N + 4*K + 1) = (2*N + 2*K) := evalRow (i := (N + 4*K + 1)) step (by clear * - a b hk; omega) h20 h30 h32 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h34 : F (2*N + 4*K + 1) = (3*K + 2) := evalRow (i := (2*N + 4*K + 1)) step (by clear * - a b hk; omega) h28 h33 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h35 : F (-2*N + 5*K + 1) = (-2*N + 5*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h36 : F (-N + 5*K + 1) = (N + K) := evalRow (i := (-N + 5*K + 1)) step (by clear * - a b hk; omega) h29 h35 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h37 : F (5*K + 1) = (-N + 6*K + 1) := evalRow (i := (5*K + 1)) step (by clear * - a b hk; omega) h30 h36 h9 h29 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h38 : F (2*N - 3*K) = (2*N - 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h39 : F (N - 2*K) = (N - 2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h40 : F (2*N - 2*K) = (N + K) := evalRow (i := (2*N - 2*K)) step (by clear * - a b hk; omega) h38 h39 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h41 : F (N - K) = (N - K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h42 : F (2*N - K) = (2*N - 2*K) := evalRow (i := (2*N - K)) step (by clear * - a b hk; omega) h40 h41 h39 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h43 : F (N + 5*K + 1) = (N + K + 1) := evalRow (i := (N + 5*K + 1)) step (by clear * - a b hk; omega) h33 h37 h18 h42 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h44 : F (2*N + K - 1) = (2*N - K - 2) := evalRow (i := (2*N + K - 1)) step (by clear * - a b hk; omega) h27 h32 h24 h26 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h45 : F (2*K - 1) = (2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h46 : F (N + 2*K - 1) = (N + K - 1) := evalRow (i := (N + 2*K - 1)) step (by clear * - a b hk; omega) h32 h45 h31 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h47 : F (2*N + 2*K - 1) = (2*N + 2*K) := evalRow (i := (2*N + 2*K - 1)) step (by clear * - a b hk; omega) h44 h46 h19 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h48 : F (N + 2*K) = (N + K) := evalRow (i := (N + 2*K)) step (by clear * - a b hk; omega) h13 h9 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h49 : F (-N + 3*K) = (-N + 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h50 : F (3*K) = (N + K) := evalRow (i := (3*K)) step (by clear * - a b hk; omega) h9 h49 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h51 : F (N + 3*K) = (4*K) := evalRow (i := (N + 3*K)) step (by clear * - a b hk; omega) h48 h50 h9 h9 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h52 : F (-N + 4*K) = (-N + 4*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h53 : F (4*K) = (3*K) := evalRow (i := (4*K)) step (by clear * - a b hk; omega) h50 h52 h49 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h54 : F (N + 4*K) = (2*N + K) := evalRow (i := (N + 4*K)) step (by clear * - a b hk; omega) h51 h53 h3 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h55 : F (2*N + 5*K + 1) = (4*N + 3*K) := evalRow (i := (2*N + 5*K + 1)) step (by clear * - a b hk; omega) h34 h43 h47 h54 (by ring) (by ring) (by ring) (by ring) (by ring)
  have last := (step (2*N + 6*K + 1) (by clear * - a b hk; omega)).1
  rw [show (2*N + 6*K + 1) - K = (2*N + 5*K + 1) by ring, h55] at last
  clear * - a b hk last
  omega

set_option maxHeartbeats 3500000 in
/-- The trace forces an illegal parent index in this range of parameters. -/
private theorem belowThree (N K : ℤ) (a : 5*K < 2*N) (b : N < 3*K) (hk : 3 ≤ K)
    (F : ℤ → ℤ) (init : ∀ i, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N))) : False := by
  have h0 : F (2*N - 3*K + 1) = (2*N - 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h1 : F (N - 2*K + 1) = (N - 2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h2 : F (K) = (K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h3 : F (N) = (N) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h4 : F (2*N - 2*K + 1) = (N + K) := evalRow (i := (2*N - 2*K + 1)) step (by clear * - a b hk; omega) h0 h1 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h5 : F (N - K + 1) = (N - K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h6 : F (2*N - K + 1) = (2*N - 2*K + 1) := evalRow (i := (2*N - K + 1)) step (by clear * - a b hk; omega) h4 h5 h1 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h7 : F (1) = (1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h8 : F (N + 1) = (N + K) := evalRow (i := (N + 1)) step (by clear * - a b hk; omega) h5 h7 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h9 : F (2*K) = (2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h10 : F (2*N + 1) = (N + K + 1) := evalRow (i := (2*N + 1)) step (by clear * - a b hk; omega) h6 h8 h9 h5 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h11 : F (K + 1) = (K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h12 : F (N + K + 1) = (N + 1) := evalRow (i := (N + K + 1)) step (by clear * - a b hk; omega) h8 h11 h7 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h13 : F (N + K) = (N + K) := evalRow (i := (N + K)) step (by clear * - a b hk; omega) h3 h2 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h14 : F (2*N + K + 1) = (2*N + K) := evalRow (i := (2*N + K + 1)) step (by clear * - a b hk; omega) h10 h12 h3 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h15 : F (2*K + 1) = (2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h16 : F (N + 2*K + 1) = (N + 2*K) := evalRow (i := (N + 2*K + 1)) step (by clear * - a b hk; omega) h12 h15 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h17 : F (2*N + 2*K + 1) = (N + 2*K + 1) := evalRow (i := (2*N + 2*K + 1)) step (by clear * - a b hk; omega) h14 h16 h11 h8 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h18 : F (-N + 3*K + 1) = (-N + 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h19 : F (3*K + 1) = (N + K) := evalRow (i := (3*K + 1)) step (by clear * - a b hk; omega) h15 h18 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h20 : F (N + 3*K + 1) = (3*K + 2) := evalRow (i := (N + 3*K + 1)) step (by clear * - a b hk; omega) h16 h19 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h21 : F (2*N - 3*K - 1) = (2*N - 3*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h22 : F (N - 2*K - 1) = (N - 2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h23 : F (2*N - 2*K - 1) = (N + K) := evalRow (i := (2*N - 2*K - 1)) step (by clear * - a b hk; omega) h21 h22 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h24 : F (N - K - 1) = (N - K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h25 : F (2*N - K - 1) = (2*N - 2*K - 1) := evalRow (i := (2*N - K - 1)) step (by clear * - a b hk; omega) h23 h24 h22 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h26 : F (N - 1) = (N - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h27 : F (2*N - 1) = (N + 2*K) := evalRow (i := (2*N - 1)) step (by clear * - a b hk; omega) h25 h26 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h28 : F (2*N + 3*K + 1) = (2*N + 3*K) := evalRow (i := (2*N + 3*K + 1)) step (by clear * - a b hk; omega) h17 h20 h13 h27 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h29 : F (-N + 4*K + 1) = (-N + 4*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h30 : F (4*K + 1) = (3*K + 1) := evalRow (i := (4*K + 1)) step (by clear * - a b hk; omega) h19 h29 h18 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h31 : F (K - 1) = (K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h32 : F (N + K - 1) = (N + K) := evalRow (i := (N + K - 1)) step (by clear * - a b hk; omega) h26 h31 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h33 : F (N + 4*K + 1) = (2*N + 2*K) := evalRow (i := (N + 4*K + 1)) step (by clear * - a b hk; omega) h20 h30 h32 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h34 : F (2*N + 4*K + 1) = (3*K + 2) := evalRow (i := (2*N + 4*K + 1)) step (by clear * - a b hk; omega) h28 h33 h11 h15 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h35 : F (-N + 5*K + 1) = (-N + 5*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h36 : F (5*K + 1) = (N + 2*K) := evalRow (i := (5*K + 1)) step (by clear * - a b hk; omega) h30 h35 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h37 : F (N + 5*K + 1) = (4*K + 1) := evalRow (i := (N + 5*K + 1)) step (by clear * - a b hk; omega) h33 h36 h18 h19 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h38 : F (2*N + K - 1) = (2*N - K - 2) := evalRow (i := (2*N + K - 1)) step (by clear * - a b hk; omega) h27 h32 h24 h26 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h39 : F (2*K - 1) = (2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h40 : F (N + 2*K - 1) = (N + K - 1) := evalRow (i := (N + 2*K - 1)) step (by clear * - a b hk; omega) h32 h39 h31 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h41 : F (2*N + 2*K - 1) = (2*N + 2*K) := evalRow (i := (2*N + 2*K - 1)) step (by clear * - a b hk; omega) h38 h40 h19 h13 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h42 : F (2*N - 3*K) = (2*N - 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h43 : F (N - 2*K) = (N - 2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h44 : F (2*N - 2*K) = (N + K) := evalRow (i := (2*N - 2*K)) step (by clear * - a b hk; omega) h42 h43 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h45 : F (N - K) = (N - K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h46 : F (2*N - K) = (2*N - 2*K) := evalRow (i := (2*N - K)) step (by clear * - a b hk; omega) h44 h45 h43 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h47 : F (2*N) = (N + 2*K) := evalRow (i := (2*N)) step (by clear * - a b hk; omega) h46 h3 h9 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h48 : F (2*N + K) = (2*N - K) := evalRow (i := (2*N + K)) step (by clear * - a b hk; omega) h47 h13 h45 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h49 : F (2*N + 5*K + 1) = (4*N + K) := evalRow (i := (2*N + 5*K + 1)) step (by clear * - a b hk; omega) h34 h37 h41 h48 (by ring) (by ring) (by ring) (by ring) (by ring)
  have last := (step (2*N + 6*K + 1) (by clear * - a b hk; omega)).1
  rw [show (2*N + 6*K + 1) - K = (2*N + 5*K + 1) by ring, h49] at last
  clear * - a b hk last
  omega

set_option maxHeartbeats 3500000 in
/-- The trace forces an illegal parent index in this range of parameters. -/
private theorem aboveThree (N K : ℤ) (a : 3*K < N) (b : 2*N+1 < 7*K) (hk : 3 ≤ K)
    (F : ℤ → ℤ) (init : ∀ i, 1 ≤ i → i ≤ N → F i = i)
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N))) : False := by
  have h0 : F (3*N - 7*K + 1) = (3*N - 7*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h1 : F (2*N - 6*K + 1) = (2*N - 6*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h2 : F (K) = (K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h3 : F (N) = (N) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h4 : F (3*N - 6*K + 1) = (N + K) := evalRow (i := (3*N - 6*K + 1)) step (by clear * - a b hk; omega) h0 h1 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h5 : F (2*N - 5*K + 1) = (2*N - 5*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h6 : F (3*N - 5*K + 1) = (3*N - 6*K + 1) := evalRow (i := (3*N - 5*K + 1)) step (by clear * - a b hk; omega) h4 h5 h1 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h7 : F (2*N - 4*K + 1) = (2*N - 4*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h8 : F (2*K) = (2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h9 : F (3*N - 4*K + 1) = (N + 2*K) := evalRow (i := (3*N - 4*K + 1)) step (by clear * - a b hk; omega) h6 h7 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h10 : F (N - 3*K + 1) = (N - 3*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h11 : F (2*N - 3*K + 1) = (N + K) := evalRow (i := (2*N - 3*K + 1)) step (by clear * - a b hk; omega) h7 h10 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h12 : F (3*N - 3*K + 1) = (4*N - 9*K + 2) := evalRow (i := (3*N - 3*K + 1)) step (by clear * - a b hk; omega) h9 h11 h5 h7 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h13 : F (N - 2*K + 1) = (N - 2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h14 : F (2*N - 2*K + 1) = (2*N - 3*K + 1) := evalRow (i := (2*N - 2*K + 1)) step (by clear * - a b hk; omega) h11 h13 h10 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h15 : F (-N + 6*K - 1) = (-N + 6*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h16 : F (-2*N + 7*K - 1) = (-2*N + 7*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h17 : F (-N + 7*K - 1) = (N + K) := evalRow (i := (-N + 7*K - 1)) step (by clear * - a b hk; omega) h15 h16 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h18 : F (N + K) = (N + K) := evalRow (i := (N + K)) step (by clear * - a b hk; omega) h3 h2 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h19 : F (3*N - 2*K + 1) = (2*N + 2*K) := evalRow (i := (3*N - 2*K + 1)) step (by clear * - a b hk; omega) h12 h14 h17 h18 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h20 : F (N - K + 1) = (N - K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h21 : F (2*N - K + 1) = (N + 2*K) := evalRow (i := (2*N - K + 1)) step (by clear * - a b hk; omega) h14 h20 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h22 : F (3*N - K + 1) = (2*N - 2*K + 1) := evalRow (i := (3*N - K + 1)) step (by clear * - a b hk; omega) h19 h21 h10 h11 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h23 : F (1) = (1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h24 : F (N + 1) = (N + K) := evalRow (i := (N + 1)) step (by clear * - a b hk; omega) h20 h23 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h25 : F (2*N + 1) = (2*N - 3*K + 2) := evalRow (i := (2*N + 1)) step (by clear * - a b hk; omega) h21 h24 h13 h20 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h26 : F (N + 2*K) = (N + K) := evalRow (i := (N + 2*K)) step (by clear * - a b hk; omega) h18 h8 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h27 : F (N - 1) = (N - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h28 : F (K - 1) = (K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h29 : F (N + K - 1) = (N + K) := evalRow (i := (N + K - 1)) step (by clear * - a b hk; omega) h27 h28 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h30 : F (2*K - 1) = (2*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h31 : F (N + 2*K - 1) = (N + K - 1) := evalRow (i := (N + 2*K - 1)) step (by clear * - a b hk; omega) h29 h30 h28 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h32 : F (3*K - 1) = (3*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h33 : F (N + 3*K - 1) = (N + 2*K) := evalRow (i := (N + 3*K - 1)) step (by clear * - a b hk; omega) h31 h32 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h34 : F (3*N + 1) = (2*N + 3*K) := evalRow (i := (3*N + 1)) step (by clear * - a b hk; omega) h22 h25 h26 h33 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h35 : F (K + 1) = (K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h36 : F (N + K + 1) = (N + 1) := evalRow (i := (N + K + 1)) step (by clear * - a b hk; omega) h24 h35 h23 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h37 : F (-N + 4*K - 1) = (-N + 4*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h38 : F (4*K - 1) = (N + K) := evalRow (i := (4*K - 1)) step (by clear * - a b hk; omega) h32 h37 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h39 : F (2*N + K + 1) = (2*N + 2*K) := evalRow (i := (2*N + K + 1)) step (by clear * - a b hk; omega) h25 h36 h38 h18 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h40 : F (3*N + K + 1) = (2*N - 3*K + 2) := evalRow (i := (3*N + K + 1)) step (by clear * - a b hk; omega) h34 h39 h13 h20 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h41 : F (2*K + 1) = (2*K + 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h42 : F (N + 2*K + 1) = (N + 2*K) := evalRow (i := (N + 2*K + 1)) step (by clear * - a b hk; omega) h36 h41 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h43 : F (2*N + 2*K + 1) = (N + K + 1) := evalRow (i := (2*N + 2*K + 1)) step (by clear * - a b hk; omega) h39 h42 h23 h24 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h44 : F (N + 4*K - 1) = (5*K - 2) := evalRow (i := (N + 4*K - 1)) step (by clear * - a b hk; omega) h33 h38 h30 h32 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h45 : F (-N + 5*K - 1) = (-N + 5*K - 1) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h46 : F (5*K - 1) = (4*K - 1) := evalRow (i := (5*K - 1)) step (by clear * - a b hk; omega) h38 h45 h37 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h47 : F (N + 5*K - 1) = (2*N + 2*K) := evalRow (i := (N + 5*K - 1)) step (by clear * - a b hk; omega) h44 h46 h24 h18 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h48 : F (2*N - 4*K) = (2*N - 4*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h49 : F (N - 3*K) = (N - 3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h50 : F (2*N - 3*K) = (N + K) := evalRow (i := (2*N - 3*K)) step (by clear * - a b hk; omega) h48 h49 h2 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h51 : F (N - 2*K) = (N - 2*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h52 : F (2*N - 2*K) = (2*N - 3*K) := evalRow (i := (2*N - 2*K)) step (by clear * - a b hk; omega) h50 h51 h49 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h53 : F (N - K) = (N - K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h54 : F (2*N - K) = (N + 2*K) := evalRow (i := (2*N - K)) step (by clear * - a b hk; omega) h52 h53 h8 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h55 : F (2*N) = (2*N - 2*K) := evalRow (i := (2*N)) step (by clear * - a b hk; omega) h54 h3 h51 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h56 : F (3*K) = (3*K) := init _ (by clear * - a b hk; omega) (by clear * - a b hk; omega)
  have h57 : F (2*N + K) = (N + 3*K) := evalRow (i := (2*N + K)) step (by clear * - a b hk; omega) h55 h18 h56 h3 (by ring) (by ring) (by ring) (by ring) (by ring)
  have h58 : F (3*N + 2*K + 1) = (3*N + 5*K) := evalRow (i := (3*N + 2*K + 1)) step (by clear * - a b hk; omega) h40 h43 h47 h57 (by ring) (by ring) (by ring) (by ring) (by ring)
  have last := (step (3*N + 3*K + 1) (by clear * - a b hk; omega)).1
  rw [show (3*N + 3*K + 1) - K = (3*N + 2*K + 1) by ring, h58] at last
  clear * - a b hk last
  omega



private theorem seedValue {N i : ℤ} {F : ℤ → ℤ} (init : ∀ j : ℤ, 1 ≤ j → j ≤ N → F j = j)
    (left : 1 ≤ i := by first | decide | (clear * - hq; omega)) (right : i ≤ N := by first | decide | (clear * - hq; omega)) : F i = i := init i left right

private theorem traceValue {N K : ℤ} {F : ℤ → ℤ}
    (step : ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧ F i = F (i-F (i-K)) + F (i-F (i-N)))
    {i a b x y c d u v w : ℤ} (ha : F a = x) (hb : F b = y) (hc : F c = u) (hd : F d = v)
    (hi : N < i := by first | decide | (clear * - hq; omega)) (e1 : i-K=a := by ring) (e2 : i-N=b := by ring)
    (e3 : i-x=c := by ring) (e4 : i-y=d := by ring) (e5 : u+v=w := by ring) : F i = w :=
  evalRow step hi ha hb hc hd e1 e2 e3 e4 e5

set_option maxHeartbeats 3500000 in
private theorem threeLine (q : ℤ) (hq : 2 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 3*q → F i = i)
    (step : ∀ i : ℤ, 3*q < i → F (i-(q)) < i ∧ F (i-(3*q)) < i ∧
       F i = F (i-F (i-(q))) + F (i-F (i-(3*q)))) : False := by
  have h0 : F ((2*q+1)) = (2*q+1) := seedValue init
  have h1 : F (1) = 1 := seedValue init
  have h2 : F (q) = q := seedValue init
  have h3 : F (3*q) = 3*q := seedValue init
  have h4 : F ((3*q+1)) = 4*q := traceValue step h0 h1 h2 h3
  have h5 : F ((q+1)) = (q+1) := seedValue init
  have h6 : F ((4*q+1)) = (3*q+1) := traceValue step h4 h5 h1 h3
  have h7 : F (2*q) = 2*q := seedValue init
  have h8 : F ((5*q+1)) = 5*q := traceValue step h6 h0 h7 h3
  have h9 : F ((6*q+1)) = (3*q+2) := traceValue step h8 h4 h5 h0
  have h10 : F ((3*q-1)) = (3*q-1) := seedValue init
  have h11 : F ((q-1)) = (q-1) := seedValue init
  have h12 : F ((4*q-1)) = 4*q := traceValue step h10 h11 h2 h3
  have h13 : F (4*q) = 4*q := traceValue step h3 h2 h2 h3
  have h14 : F ((7*q+1)) = 8*q := traceValue step h9 h6 h12 h13
  have h15 : F ((8*q+1)) = (4*q+1) := traceValue step h14 h8 h1 h4
  have h16 : F (5*q) = 4*q := traceValue step h13 h7 h2 h3
  have h17 : F ((2*q-1)) = (2*q-1) := seedValue init
  have h18 : F ((5*q-1)) = (4*q-1) := traceValue step h12 h17 h11 h3
  have h19 : F ((6*q-1)) = 5*q := traceValue step h18 h10 h7 h3
  have h20 : F ((9*q+1)) = 9*q := traceValue step h15 h9 h16 h19
  have h21 : F ((10*q+1)) = (3*q+2) := traceValue step h20 h14 h5 h0
  have h22 : F ((7*q-1)) = (5*q-2) := traceValue step h19 h12 h17 h10
  have h23 : F ((8*q-1)) = 8*q := traceValue step h22 h18 h4 h13
  have h24 : F (6*q) = 5*q := traceValue step h16 h3 h7 h3
  have h25 : F (7*q) = 5*q := traceValue step h24 h13 h7 h3
  have h26 : F ((11*q+1)) = 13*q := traceValue step h21 h15 h23 h25
  have invalid := (step ((12*q+1)) (by clear * - hq; omega)).1
  rw [show ((12*q+1):ℤ)-(q) = (11*q+1) by ring, h26] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperOdd (q : ℤ) (hq : 1 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ (7*q+3) → F i = i)
    (step : ∀ i : ℤ, (7*q+3) < i → F (i-((2*q+1))) < i ∧ F (i-((7*q+3))) < i ∧
       F i = F (i-F (i-((2*q+1)))) + F (i-F (i-((7*q+3))))) : False := by
  have h0 : F ((7*q+3)) = (7*q+3) := seedValue init
  have h1 : F ((2*q+1)) = (2*q+1) := seedValue init
  have h2 : F ((9*q+4)) = (9*q+4) := traceValue step h0 h1 h1 h0
  have h3 : F ((4*q+2)) = (4*q+2) := seedValue init
  have h4 : F ((11*q+5)) = (9*q+4) := traceValue step h2 h3 h1 h0
  have h5 : F ((6*q+3)) = (6*q+3) := seedValue init
  have h6 : F ((13*q+6)) = (11*q+5) := traceValue step h4 h5 h3 h0
  have h7 : F ((q+1)) = (q+1) := seedValue init
  have h8 : F ((8*q+4)) = (9*q+4) := traceValue step h5 h7 h1 h0
  have h9 : F ((15*q+7)) = (10*q+5) := traceValue step h6 h8 h3 h5
  have h10 : F ((3*q+2)) = (3*q+2) := seedValue init
  have h11 : F ((10*q+5)) = (8*q+4) := traceValue step h8 h10 h7 h0
  have h12 : F ((17*q+8)) = (16*q+7) := traceValue step h9 h11 h0 h2
  have h13 : F ((5*q+3)) = (5*q+3) := seedValue init
  have h14 : F ((12*q+6)) = (11*q+5) := traceValue step h11 h13 h3 h0
  have h15 : F ((19*q+9)) = (12*q+6) := traceValue step h12 h14 h10 h8
  have h16 : F (1) = 1 := seedValue init
  have h17 : F ((7*q+4)) = (9*q+4) := traceValue step h13 h16 h1 h0
  have h18 : F ((14*q+7)) = (8*q+5) := traceValue step h14 h17 h10 h13
  have h19 : F ((7*q+2)) = (7*q+2) := seedValue init
  have h20 : F (2*q) = 2*q := seedValue init
  have h21 : F ((9*q+3)) = (9*q+4) := traceValue step h19 h20 h1 h0
  have h22 : F ((4*q+1)) = (4*q+1) := seedValue init
  have h23 : F ((11*q+4)) = (9*q+3) := traceValue step h21 h22 h20 h0
  have h24 : F ((6*q+2)) = (6*q+2) := seedValue init
  have h25 : F ((13*q+5)) = (11*q+5) := traceValue step h23 h24 h3 h0
  have h26 : F ((21*q+10)) = (20*q+9) := traceValue step h15 h18 h2 h25
  have h27 : F ((2*q+2)) = (2*q+2) := seedValue init
  have h28 : F ((9*q+5)) = (7*q+4) := traceValue step h17 h27 h16 h0
  have h29 : F (q) = q := seedValue init
  have h30 : F ((8*q+3)) = (9*q+4) := traceValue step h24 h29 h1 h0
  have h31 : F ((16*q+8)) = (18*q+8) := traceValue step h18 h28 h30 h2
  have h32 : F ((23*q+11)) = (8*q+5) := traceValue step h26 h31 h10 h13
  have h33 : F ((4*q+3)) = (4*q+3) := seedValue init
  have h34 : F ((11*q+6)) = (11*q+5) := traceValue step h28 h33 h3 h0
  have h35 : F ((18*q+9)) = (9*q+5) := traceValue step h31 h34 h16 h17
  have h36 : F ((15*q+6)) = (10*q+3) := traceValue step h25 h30 h22 h24
  have h37 : F ((3*q+1)) = (3*q+1) := seedValue init
  have h38 : F ((10*q+4)) = (8*q+3) := traceValue step h30 h37 h29 h0
  have h39 : F ((17*q+7)) = (18*q+8) := traceValue step h36 h38 h17 h2
  have h40 : F ((5*q+2)) = (5*q+2) := seedValue init
  have h41 : F ((12*q+5)) = (11*q+5) := traceValue step h38 h40 h3 h0
  have h42 : F ((14*q+6)) = (10*q+4) := traceValue step h41 h0 h37 h0
  have h43 : F ((16*q+7)) = (13*q+6) := traceValue step h42 h2 h5 h0
  have h44 : F ((25*q+12)) = (31*q+14) := traceValue step h32 h35 h39 h43
  have invalid := (step ((27*q+13)) (by clear * - hq; omega)).1
  rw [show ((27*q+13):ℤ)-((2*q+1)) = (25*q+12) by ring, h44] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperSix (q : ℤ) (hq : 1 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 21*q → F i = i)
    (step : ∀ i : ℤ, 21*q < i → F (i-(6*q)) < i ∧ F (i-(21*q)) < i ∧
       F i = F (i-F (i-(6*q))) + F (i-F (i-(21*q)))) : False := by
  have h0 : F (16*q) = 16*q := seedValue init
  have h1 : F (q) = q := seedValue init
  have h2 : F (6*q) = 6*q := seedValue init
  have h3 : F (21*q) = 21*q := seedValue init
  have h4 : F (22*q) = 27*q := traceValue step h0 h1 h2 h3
  have h5 : F (7*q) = 7*q := seedValue init
  have h6 : F (28*q) = 22*q := traceValue step h4 h5 h1 h3
  have h7 : F (13*q) = 13*q := seedValue init
  have h8 : F (12*q) = 12*q := seedValue init
  have h9 : F (34*q) = 33*q := traceValue step h6 h7 h8 h3
  have h10 : F (19*q) = 19*q := seedValue init
  have h11 : F (40*q) = 28*q := traceValue step h9 h10 h5 h3
  have h12 : F (4*q) = 4*q := seedValue init
  have h13 : F (25*q) = 27*q := traceValue step h10 h12 h2 h3
  have h14 : F (18*q) = 18*q := seedValue init
  have h15 : F (46*q) = 37*q := traceValue step h11 h13 h14 h10
  have h16 : F (10*q) = 10*q := seedValue init
  have h17 : F (31*q) = 25*q := traceValue step h13 h16 h12 h3
  have h18 : F (15*q) = 15*q := seedValue init
  have h19 : F (27*q) = 27*q := traceValue step h3 h2 h2 h3
  have h20 : F (52*q) = 42*q := traceValue step h15 h17 h18 h19
  have h21 : F (37*q) = 33*q := traceValue step h17 h0 h8 h3
  have h22 : F (58*q) = 43*q := traceValue step h20 h21 h0 h13
  have h23 : F (43*q) = 26*q := traceValue step h21 h4 h16 h0
  have h24 : F (20*q) = 20*q := seedValue init
  have h25 : F (5*q) = 5*q := seedValue init
  have h26 : F (26*q) = 27*q := traceValue step h24 h25 h2 h3
  have h27 : F (11*q) = 11*q := seedValue init
  have h28 : F (32*q) = 26*q := traceValue step h26 h27 h25 h3
  have h29 : F (17*q) = 17*q := seedValue init
  have h30 : F (38*q) = 33*q := traceValue step h28 h29 h8 h3
  have h31 : F (64*q) = 54*q := traceValue step h22 h23 h3 h30
  have h32 : F (2*q) = 2*q := seedValue init
  have h33 : F (23*q) = 27*q := traceValue step h29 h32 h2 h3
  have h34 : F (49*q) = 54*q := traceValue step h23 h6 h33 h19
  have h35 : F (70*q) = 32*q := traceValue step h31 h34 h0 h0
  have h36 : F (55*q) = 28*q := traceValue step h34 h9 h1 h4
  have h37 : F (44*q) = 28*q := traceValue step h30 h33 h27 h29
  have h38 : F (3*q) = 3*q := seedValue init
  have h39 : F (24*q) = 27*q := traceValue step h14 h38 h2 h3
  have h40 : F (9*q) = 9*q := seedValue init
  have h41 : F (30*q) = 24*q := traceValue step h39 h40 h38 h3
  have h42 : F (36*q) = 33*q := traceValue step h41 h18 h8 h3
  have h43 : F (42*q) = 30*q := traceValue step h42 h3 h40 h3
  have h44 : F (48*q) = 39*q := traceValue step h43 h19 h14 h3
  have h45 : F (76*q) = 67*q := traceValue step h35 h36 h37 h44
  have h46 : F (33*q) = 27*q := traceValue step h19 h8 h2 h3
  have h47 : F (61*q) = 54*q := traceValue step h36 h11 h46 h46
  have h48 : F (82*q) = 37*q := traceValue step h45 h47 h18 h6
  have h49 : F (67*q) = 37*q := traceValue step h47 h15 h7 h41
  have h50 : F (39*q) = 33*q := traceValue step h46 h14 h8 h3
  have h51 : F (45*q) = 30*q := traceValue step h50 h39 h8 h14
  have h52 : F (51*q) = 48*q := traceValue step h51 h41 h3 h19
  have h53 : F (88*q) = 96*q := traceValue step h48 h49 h52 h52
  have invalid := (step (94*q) (by clear * - hq; omega)).1
  rw [show (94*q:ℤ)-(6*q) = 88*q by ring, h53] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperSixTwo (q : ℤ) (hq : 1 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ (21*q+7) → F i = i)
    (step : ∀ i : ℤ, (21*q+7) < i → F (i-((6*q+2))) < i ∧ F (i-((21*q+7))) < i ∧
       F i = F (i-F (i-((6*q+2)))) + F (i-F (i-((21*q+7))))) : False := by
  have h0 : F ((16*q+6)) = (16*q+6) := seedValue init
  have h1 : F ((q+1)) = (q+1) := seedValue init
  have h2 : F ((6*q+2)) = (6*q+2) := seedValue init
  have h3 : F ((21*q+7)) = (21*q+7) := seedValue init
  have h4 : F ((22*q+8)) = (27*q+9) := traceValue step h0 h1 h2 h3
  have h5 : F ((7*q+3)) = (7*q+3) := seedValue init
  have h6 : F ((28*q+10)) = (22*q+8) := traceValue step h4 h5 h1 h3
  have h7 : F ((13*q+5)) = (13*q+5) := seedValue init
  have h8 : F ((12*q+4)) = (12*q+4) := seedValue init
  have h9 : F ((34*q+12)) = (33*q+11) := traceValue step h6 h7 h8 h3
  have h10 : F ((19*q+7)) = (19*q+7) := seedValue init
  have h11 : F ((40*q+14)) = (28*q+10) := traceValue step h9 h10 h5 h3
  have h12 : F ((4*q+2)) = (4*q+2) := seedValue init
  have h13 : F ((25*q+9)) = (27*q+9) := traceValue step h10 h12 h2 h3
  have h14 : F ((18*q+6)) = (18*q+6) := seedValue init
  have h15 : F ((46*q+16)) = (37*q+13) := traceValue step h11 h13 h14 h10
  have h16 : F ((10*q+4)) = (10*q+4) := seedValue init
  have h17 : F ((31*q+11)) = (25*q+9) := traceValue step h13 h16 h12 h3
  have h18 : F ((15*q+5)) = (15*q+5) := seedValue init
  have h19 : F ((27*q+9)) = (27*q+9) := traceValue step h3 h2 h2 h3
  have h20 : F ((52*q+18)) = (42*q+14) := traceValue step h15 h17 h18 h19
  have h21 : F ((37*q+13)) = (33*q+11) := traceValue step h17 h0 h8 h3
  have h22 : F ((58*q+20)) = (43*q+15) := traceValue step h20 h21 h0 h13
  have h23 : F ((43*q+15)) = (26*q+10) := traceValue step h21 h4 h16 h0
  have h24 : F ((20*q+6)) = (20*q+6) := seedValue init
  have h25 : F ((5*q+1)) = (5*q+1) := seedValue init
  have h26 : F ((26*q+8)) = (27*q+9) := traceValue step h24 h25 h2 h3
  have h27 : F ((11*q+3)) = (11*q+3) := seedValue init
  have h28 : F ((32*q+10)) = (26*q+8) := traceValue step h26 h27 h25 h3
  have h29 : F ((17*q+5)) = (17*q+5) := seedValue init
  have h30 : F ((38*q+12)) = (33*q+11) := traceValue step h28 h29 h8 h3
  have h31 : F ((64*q+22)) = (54*q+18) := traceValue step h22 h23 h3 h30
  have h32 : F (2*q) = 2*q := seedValue init
  have h33 : F ((23*q+7)) = (27*q+9) := traceValue step h29 h32 h2 h3
  have h34 : F ((49*q+17)) = (54*q+18) := traceValue step h23 h6 h33 h19
  have h35 : F ((70*q+24)) = (32*q+12) := traceValue step h31 h34 h0 h0
  have h36 : F ((55*q+19)) = (28*q+10) := traceValue step h34 h9 h1 h4
  have h37 : F ((44*q+14)) = (28*q+8) := traceValue step h30 h33 h27 h29
  have h38 : F ((3*q+1)) = (3*q+1) := seedValue init
  have h39 : F ((24*q+8)) = (27*q+9) := traceValue step h14 h38 h2 h3
  have h40 : F ((9*q+3)) = (9*q+3) := seedValue init
  have h41 : F ((30*q+10)) = (24*q+8) := traceValue step h39 h40 h38 h3
  have h42 : F ((36*q+12)) = (33*q+11) := traceValue step h41 h18 h8 h3
  have h43 : F ((42*q+14)) = (30*q+10) := traceValue step h42 h3 h40 h3
  have h44 : F ((48*q+16)) = (39*q+13) := traceValue step h43 h19 h14 h3
  have h45 : F ((76*q+26)) = (67*q+21) := traceValue step h35 h36 h37 h44
  have h46 : F ((33*q+11)) = (27*q+9) := traceValue step h19 h8 h2 h3
  have h47 : F ((61*q+21)) = (54*q+18) := traceValue step h36 h11 h46 h46
  have h48 : F ((15*q+7)) = (15*q+7) := seedValue init
  have h49 : F ((82*q+28)) = (37*q+15) := traceValue step h45 h47 h48 h6
  have h50 : F ((67*q+23)) = (37*q+13) := traceValue step h47 h15 h7 h41
  have h51 : F ((21*q+5)) = (21*q+5) := seedValue init
  have h52 : F (6*q) = 6*q := seedValue init
  have h53 : F ((27*q+7)) = (27*q+9) := traceValue step h51 h52 h2 h3
  have h54 : F ((12*q+2)) = (12*q+2) := seedValue init
  have h55 : F ((33*q+9)) = (27*q+7) := traceValue step h53 h54 h52 h3
  have h56 : F ((18*q+4)) = (18*q+4) := seedValue init
  have h57 : F ((39*q+11)) = (33*q+11) := traceValue step h55 h56 h8 h3
  have h58 : F ((3*q-1)) = (3*q-1) := seedValue init
  have h59 : F ((24*q+6)) = (27*q+9) := traceValue step h56 h58 h2 h3
  have h60 : F ((45*q+13)) = (30*q+6) := traceValue step h57 h59 h54 h56
  have h61 : F ((9*q+1)) = (9*q+1) := seedValue init
  have h62 : F ((30*q+8)) = (24*q+6) := traceValue step h59 h61 h58 h3
  have h63 : F (2) = 2 := seedValue init
  have h64 : F ((21*q+9)) = (27*q+9) := traceValue step h48 h63 h2 h3
  have h65 : F ((51*q+15)) = (54*q+18) := traceValue step h60 h62 h64 h19
  have h66 : F ((39*q+13)) = (33*q+11) := traceValue step h46 h14 h8 h3
  have h67 : F ((45*q+15)) = (30*q+10) := traceValue step h66 h39 h8 h14
  have h68 : F ((51*q+17)) = (48*q+16) := traceValue step h67 h41 h3 h19
  have h69 : F ((88*q+30)) = (102*q+34) := traceValue step h49 h50 h65 h68
  have invalid := (step ((94*q+32)) (by clear * - hq; omega)).1
  rw [show ((94*q+32):ℤ)-((6*q+2)) = (88*q+30) by ring, h69] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem upperSixFour (q : ℤ) (hq : 0 ≤ q) (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ (21*q+14) → F i = i)
    (step : ∀ i : ℤ, (21*q+14) < i → F (i-((6*q+4))) < i ∧ F (i-((21*q+14))) < i ∧
       F i = F (i-F (i-((6*q+4)))) + F (i-F (i-((21*q+14))))) : False := by
  have h0 : F ((16*q+11)) = (16*q+11) := seedValue init
  have h1 : F ((q+1)) = (q+1) := seedValue init
  have h2 : F ((6*q+4)) = (6*q+4) := seedValue init
  have h3 : F ((21*q+14)) = (21*q+14) := seedValue init
  have h4 : F ((22*q+15)) = (27*q+18) := traceValue step h0 h1 h2 h3
  have h5 : F ((7*q+5)) = (7*q+5) := seedValue init
  have h6 : F ((28*q+19)) = (22*q+15) := traceValue step h4 h5 h1 h3
  have h7 : F ((13*q+9)) = (13*q+9) := seedValue init
  have h8 : F ((12*q+8)) = (12*q+8) := seedValue init
  have h9 : F ((34*q+23)) = (33*q+22) := traceValue step h6 h7 h8 h3
  have h10 : F ((19*q+13)) = (19*q+13) := seedValue init
  have h11 : F ((40*q+27)) = (28*q+19) := traceValue step h9 h10 h5 h3
  have h12 : F ((4*q+3)) = (4*q+3) := seedValue init
  have h13 : F ((25*q+17)) = (27*q+18) := traceValue step h10 h12 h2 h3
  have h14 : F ((18*q+12)) = (18*q+12) := seedValue init
  have h15 : F ((46*q+31)) = (37*q+25) := traceValue step h11 h13 h14 h10
  have h16 : F ((10*q+7)) = (10*q+7) := seedValue init
  have h17 : F ((31*q+21)) = (25*q+17) := traceValue step h13 h16 h12 h3
  have h18 : F ((15*q+10)) = (15*q+10) := seedValue init
  have h19 : F ((27*q+18)) = (27*q+18) := traceValue step h3 h2 h2 h3
  have h20 : F ((52*q+35)) = (42*q+28) := traceValue step h15 h17 h18 h19
  have h21 : F ((37*q+25)) = (33*q+22) := traceValue step h17 h0 h8 h3
  have h22 : F ((58*q+39)) = (43*q+29) := traceValue step h20 h21 h0 h13
  have h23 : F ((43*q+29)) = (26*q+18) := traceValue step h21 h4 h16 h0
  have h24 : F ((20*q+13)) = (20*q+13) := seedValue init
  have h25 : F ((5*q+3)) = (5*q+3) := seedValue init
  have h26 : F ((26*q+17)) = (27*q+18) := traceValue step h24 h25 h2 h3
  have h27 : F ((11*q+7)) = (11*q+7) := seedValue init
  have h28 : F ((32*q+21)) = (26*q+17) := traceValue step h26 h27 h25 h3
  have h29 : F ((17*q+11)) = (17*q+11) := seedValue init
  have h30 : F ((38*q+25)) = (33*q+22) := traceValue step h28 h29 h8 h3
  have h31 : F ((64*q+43)) = (54*q+36) := traceValue step h22 h23 h3 h30
  have h32 : F ((2*q+1)) = (2*q+1) := seedValue init
  have h33 : F ((23*q+15)) = (27*q+18) := traceValue step h29 h32 h2 h3
  have h34 : F ((49*q+33)) = (54*q+36) := traceValue step h23 h6 h33 h19
  have h35 : F ((70*q+47)) = (32*q+22) := traceValue step h31 h34 h0 h0
  have h36 : F ((55*q+37)) = (28*q+19) := traceValue step h34 h9 h1 h4
  have h37 : F ((44*q+29)) = (28*q+18) := traceValue step h30 h33 h27 h29
  have h38 : F ((3*q+2)) = (3*q+2) := seedValue init
  have h39 : F ((24*q+16)) = (27*q+18) := traceValue step h14 h38 h2 h3
  have h40 : F ((9*q+6)) = (9*q+6) := seedValue init
  have h41 : F ((30*q+20)) = (24*q+16) := traceValue step h39 h40 h38 h3
  have h42 : F ((36*q+24)) = (33*q+22) := traceValue step h41 h18 h8 h3
  have h43 : F ((42*q+28)) = (30*q+20) := traceValue step h42 h3 h40 h3
  have h44 : F ((48*q+32)) = (39*q+26) := traceValue step h43 h19 h14 h3
  have h45 : F ((76*q+51)) = (67*q+44) := traceValue step h35 h36 h37 h44
  have h46 : F ((33*q+22)) = (27*q+18) := traceValue step h19 h8 h2 h3
  have h47 : F ((61*q+41)) = (54*q+36) := traceValue step h36 h11 h46 h46
  have h48 : F ((15*q+11)) = (15*q+11) := seedValue init
  have h49 : F ((82*q+55)) = (37*q+26) := traceValue step h45 h47 h48 h6
  have h50 : F ((67*q+45)) = (37*q+25) := traceValue step h47 h15 h7 h41
  have h51 : F ((21*q+13)) = (21*q+13) := seedValue init
  have h52 : F ((6*q+3)) = (6*q+3) := seedValue init
  have h53 : F ((27*q+17)) = (27*q+18) := traceValue step h51 h52 h2 h3
  have h54 : F ((12*q+7)) = (12*q+7) := seedValue init
  have h55 : F ((33*q+21)) = (27*q+17) := traceValue step h53 h54 h52 h3
  have h56 : F ((18*q+11)) = (18*q+11) := seedValue init
  have h57 : F ((39*q+25)) = (33*q+22) := traceValue step h55 h56 h8 h3
  have h58 : F ((3*q+1)) = (3*q+1) := seedValue init
  have h59 : F ((24*q+15)) = (27*q+18) := traceValue step h56 h58 h2 h3
  have h60 : F ((45*q+29)) = (30*q+18) := traceValue step h57 h59 h54 h56
  have h61 : F ((9*q+5)) = (9*q+5) := seedValue init
  have h62 : F ((30*q+19)) = (24*q+15) := traceValue step h59 h61 h58 h3
  have h63 : F (1) = 1 := seedValue init
  have h64 : F ((21*q+15)) = (27*q+18) := traceValue step h48 h63 h2 h3
  have h65 : F ((51*q+33)) = (54*q+36) := traceValue step h60 h62 h64 h19
  have h66 : F ((39*q+26)) = (33*q+22) := traceValue step h46 h14 h8 h3
  have h67 : F ((45*q+30)) = (30*q+20) := traceValue step h66 h39 h8 h14
  have h68 : F ((51*q+34)) = (48*q+32) := traceValue step h67 h41 h3 h19
  have h69 : F ((88*q+59)) = (102*q+68) := traceValue step h49 h50 h65 h68
  have invalid := (step ((94*q+63)) (by clear * - hq; omega)).1
  rw [show ((94*q+63):ℤ)-((6*q+4)) = (88*q+59) by ring, h69] at invalid
  clear * - invalid hq
  omega

set_option maxHeartbeats 3500000 in
private theorem seed3at1 (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 3 → F i = i)
    (step : ∀ i : ℤ, 3 < i → F (i-(1)) < i ∧ F (i-(3)) < i ∧
       F i = F (i-F (i-(1))) + F (i-F (i-(3)))) : False := by
  have h0 : F (3) = 3 := seedValue init
  have h1 : F (1) = 1 := seedValue init
  have h2 : F (4) = 4 := traceValue step h0 h1 h1 h0
  have h3 : F (2) = 2 := seedValue init
  have h4 : F (5) = 4 := traceValue step h2 h3 h1 h0
  have h5 : F (6) = 5 := traceValue step h4 h0 h3 h0
  have h6 : F (7) = 5 := traceValue step h5 h2 h3 h0
  have h7 : F (8) = 7 := traceValue step h6 h4 h0 h2
  have h8 : F (9) = 6 := traceValue step h7 h5 h3 h2
  have h9 : F (10) = 8 := traceValue step h8 h6 h2 h4
  have h10 : F (11) = 7 := traceValue step h9 h7 h0 h2
  have h11 : F (12) = 9 := traceValue step h10 h8 h4 h5
  have h12 : F (13) = 8 := traceValue step h11 h9 h2 h4
  have h13 : F (14) = 10 := traceValue step h12 h10 h5 h6
  have h14 : F (15) = 9 := traceValue step h13 h11 h4 h5
  have h15 : F (16) = 12 := traceValue step h14 h12 h6 h7
  have h16 : F (17) = 9 := traceValue step h15 h13 h4 h6
  have h17 : F (18) = 12 := traceValue step h16 h14 h8 h8
  have h18 : F (19) = 10 := traceValue step h17 h15 h6 h6
  have h19 : F (20) = 15 := traceValue step h18 h16 h9 h10
  have h20 : F (21) = 11 := traceValue step h19 h17 h5 h8
  have h21 : F (22) = 16 := traceValue step h20 h18 h10 h11
  have h22 : F (23) = 12 := traceValue step h21 h19 h6 h7
  have h23 : F (24) = 17 := traceValue step h22 h20 h11 h12
  have h24 : F (25) = 13 := traceValue step h23 h21 h7 h8
  have h25 : F (26) = 18 := traceValue step h24 h22 h12 h13
  have h26 : F (27) = 14 := traceValue step h25 h23 h8 h9
  have h27 : F (28) = 19 := traceValue step h26 h24 h13 h14
  have h28 : F (29) = 15 := traceValue step h27 h25 h9 h10
  have h29 : F (30) = 21 := traceValue step h28 h26 h14 h15
  have h30 : F (31) = 17 := traceValue step h29 h27 h9 h11
  have h31 : F (32) = 18 := traceValue step h30 h28 h14 h16
  have h32 : F (33) = 18 := traceValue step h31 h29 h14 h11
  have h33 : F (34) = 21 := traceValue step h32 h30 h15 h16
  have h34 : F (35) = 19 := traceValue step h33 h31 h13 h16
  have h35 : F (36) = 21 := traceValue step h34 h32 h16 h17
  have h36 : F (37) = 24 := traceValue step h35 h33 h15 h15
  have h37 : F (38) = 20 := traceValue step h36 h34 h13 h18
  have h38 : F (39) = 22 := traceValue step h37 h35 h18 h17
  have h39 : F (40) = 24 := traceValue step h38 h36 h17 h15
  have h40 : F (41) = 20 := traceValue step h39 h37 h16 h20
  have h41 : F (42) = 31 := traceValue step h40 h38 h21 h19
  have h42 : F (43) = 19 := traceValue step h41 h39 h11 h18
  have h43 : F (44) = 30 := traceValue step h42 h40 h24 h23
  have h44 : F (45) = 19 := traceValue step h43 h41 h14 h13
  have h45 : F (46) = 28 := traceValue step h44 h42 h26 h26
  have h46 : F (47) = 19 := traceValue step h45 h43 h18 h16
  have h47 : F (48) = 30 := traceValue step h46 h44 h28 h28
  have h48 : F (49) = 21 := traceValue step h47 h45 h18 h20
  have h49 : F (50) = 32 := traceValue step h48 h46 h28 h30
  have h50 : F (51) = 21 := traceValue step h49 h47 h18 h20
  have h51 : F (52) = 34 := traceValue step h50 h48 h30 h30
  have h52 : F (53) = 21 := traceValue step h51 h49 h18 h20
  have h53 : F (54) = 36 := traceValue step h52 h50 h32 h32
  have h54 : F (55) = 21 := traceValue step h53 h51 h18 h20
  have h55 : F (56) = 38 := traceValue step h54 h52 h34 h34
  have h56 : F (57) = 21 := traceValue step h55 h53 h18 h20
  have h57 : F (58) = 48 := traceValue step h56 h54 h36 h36
  have h58 : F (59) = 18 := traceValue step h57 h55 h10 h20
  have h59 : F (60) = 53 := traceValue step h58 h56 h41 h38
  have h60 : F (61) = 15 := traceValue step h59 h57 h7 h12
  have h61 : F (62) = 49 := traceValue step h60 h58 h46 h43
  have h62 : F (63) = 18 := traceValue step h61 h59 h13 h9
  have h63 : F (64) = 49 := traceValue step h62 h60 h45 h48
  have h64 : F (65) = 24 := traceValue step h63 h61 h15 h15
  have h65 : F (66) = 61 := traceValue step h64 h62 h41 h47
  have h66 : F (67) = 17 := traceValue step h65 h63 h5 h17
  have h67 : F (68) = 51 := traceValue step h66 h64 h50 h43
  have h68 : F (69) = 19 := traceValue step h67 h65 h17 h7
  have h69 : F (70) = 42 := traceValue step h68 h66 h50 h52
  have h70 : F (71) = 30 := traceValue step h69 h67 h28 h19
  have h71 : F (72) = 52 := traceValue step h70 h68 h41 h52
  have h72 : F (73) = 28 := traceValue step h71 h69 h20 h30
  have h73 : F (74) = 58 := traceValue step h72 h70 h45 h43
  have h74 : F (75) = 21 := traceValue step h73 h71 h16 h22
  have h75 : F (76) = 51 := traceValue step h74 h72 h54 h47
  have h76 : F (77) = 28 := traceValue step h75 h73 h25 h18
  have h77 : F (78) = 53 := traceValue step h76 h74 h49 h56
  have h78 : F (79) = 37 := traceValue step h77 h75 h25 h27
  have h79 : F (80) = 53 := traceValue step h78 h76 h42 h51
  have h80 : F (81) = 38 := traceValue step h79 h77 h27 h27
  have h81 : F (82) = 49 := traceValue step h80 h78 h43 h44
  have h82 : F (83) = 42 := traceValue step h81 h79 h33 h29
  have h83 : F (84) = 59 := traceValue step h82 h80 h41 h45
  have h84 : F (85) = 39 := traceValue step h83 h81 h25 h35
  have h85 : F (86) = 49 := traceValue step h84 h82 h46 h43
  have h86 : F (87) = 39 := traceValue step h85 h83 h37 h27
  have h87 : F (88) = 42 := traceValue step h86 h84 h48 h48
  have h88 : F (89) = 43 := traceValue step h87 h85 h46 h39
  have h89 : F (90) = 40 := traceValue step h88 h86 h46 h50
  have h90 : F (91) = 42 := traceValue step h89 h87 h50 h48
  have h91 : F (92) = 53 := traceValue step h90 h88 h49 h48
  have h92 : F (93) = 45 := traceValue step h91 h89 h39 h52
  have h93 : F (94) = 55 := traceValue step h92 h90 h48 h51
  have h94 : F (95) = 55 := traceValue step h93 h91 h39 h41
  have h95 : F (96) = 41 := traceValue step h94 h92 h40 h50
  have h96 : F (97) = 69 := traceValue step h95 h93 h55 h41
  have h97 : F (98) = 34 := traceValue step h96 h94 h28 h42
  have h98 : F (99) = 72 := traceValue step h97 h95 h64 h57
  have h99 : F (100) = 36 := traceValue step h98 h96 h27 h30
  have h100 : F (101) = 41 := traceValue step h99 h97 h64 h66
  have h101 : F (102) = 36 := traceValue step h100 h98 h60 h29
  have h102 : F (103) = 34 := traceValue step h101 h99 h66 h66
  have h103 : F (104) = 60 := traceValue step h102 h100 h69 h62
  have h104 : F (105) = 38 := traceValue step h103 h101 h44 h68
  have h105 : F (106) = 103 := traceValue step h104 h102 h67 h71
  have h106 : F (107) = 23 := traceValue step h105 h103 h2 h46
  have h107 : F (108) = 81 := traceValue step h106 h104 h84 h69
  have h108 : F (109) = 24 := traceValue step h107 h105 h27 h5
  have h109 : F (110) = 88 := traceValue step h108 h106 h85 h86
  have h110 : F (111) = 33 := traceValue step h109 h107 h22 h29
  have h111 : F (112) = 79 := traceValue step h110 h108 h78 h87
  have h112 : F (113) = 34 := traceValue step h111 h109 h33 h24
  have h113 : F (114) = 91 := traceValue step h112 h110 h79 h80
  have h114 : F (115) = 38 := traceValue step h113 h111 h23 h35
  have h115 : F (116) = 102 := traceValue step h114 h112 h77 h81
  have h116 : F (117) = 27 := traceValue step h115 h113 h14 h25
  have h117 : F (118) = 95 := traceValue step h116 h114 h90 h79
  have h118 : F (119) = 26 := traceValue step h117 h115 h23 h16
  have h119 : F (120) = 100 := traceValue step h118 h116 h93 h92
  have h120 : F (121) = 29 := traceValue step h119 h117 h20 h25
  have h121 : F (122) = 86 := traceValue step h120 h118 h92 h95
  have h122 : F (123) = 36 := traceValue step h121 h119 h36 h22
  have h123 : F (124) = 97 := traceValue step h122 h120 h87 h94
  have h124 : F (125) = 41 := traceValue step h123 h121 h27 h38
  have h125 : F (126) = 79 := traceValue step h124 h122 h84 h89
  have h126 : F (127) = 51 := traceValue step h125 h123 h47 h29
  have h127 : F (128) = 67 := traceValue step h126 h124 h76 h86
  have h128 : F (129) = 81 := traceValue step h127 h125 h61 h49
  have h129 : F (130) = 58 := traceValue step h128 h126 h48 h78
  have h130 : F (131) = 77 := traceValue step h129 h127 h72 h63
  have h131 : F (132) = 42 := traceValue step h130 h128 h54 h50
  have h132 : F (133) = 63 := traceValue step h131 h129 h90 h74
  have h133 : F (134) = 51 := traceValue step h132 h130 h70 h56
  have h134 : F (135) = 104 := traceValue step h133 h131 h83 h92
  have h135 : F (136) = 46 := traceValue step h134 h132 h31 h72
  have h136 : F (137) = 91 := traceValue step h135 h133 h90 h85
  have h137 : F (138) = 40 := traceValue step h136 h134 h46 h33
  have h138 : F (139) = 117 := traceValue step h137 h135 h98 h92
  have h139 : F (140) = 33 := traceValue step h138 h136 h22 h48
  have h140 : F (141) = 122 := traceValue step h139 h137 h107 h100
  have h141 : F (142) = 28 := traceValue step h140 h138 h19 h24
  have h142 : F (143) = 126 := traceValue step h141 h139 h114 h109
  have h143 : F (144) = 28 := traceValue step h142 h140 h17 h21
  have h144 : F (145) = 54 := traceValue step h143 h141 h116 h116
  have h145 : F (146) = 68 := traceValue step h144 h142 h91 h19
  have h146 : F (147) = 63 := traceValue step h145 h143 h78 h118
  have h147 : F (148) = 94 := traceValue step h146 h144 h84 h93
  have h148 : F (149) = 59 := traceValue step h147 h145 h54 h80
  have h149 : F (150) = 81 := traceValue step h148 h146 h90 h86
  have h150 : F (151) = 63 := traceValue step h149 h147 h69 h56
  have h151 : F (152) = 88 := traceValue step h150 h148 h88 h92
  have h152 : F (153) = 76 := traceValue step h151 h149 h64 h71
  have h153 : F (154) = 95 := traceValue step h152 h150 h77 h90
  have h154 : F (155) = 70 := traceValue step h153 h151 h59 h66
  have h155 : F (156) = 102 := traceValue step h154 h152 h85 h79
  have h156 : F (157) = 70 := traceValue step h155 h153 h54 h61
  have h157 : F (158) = 84 := traceValue step h156 h154 h87 h87
  have h158 : F (159) = 42 := traceValue step h157 h155 h74 h56
  have h159 : F (160) = 135 := traceValue step h158 h156 h117 h89
  have h160 : F (161) = 46 := traceValue step h159 h157 h25 h76
  have h161 : F (162) = 202 := traceValue step h160 h158 h115 h119
  have invalid := (step (163) (by decide)).1
  rw [show (163:ℤ)-(1) = 162 by ring, h161] at invalid
  clear * - invalid
  omega

set_option maxHeartbeats 3500000 in
private theorem seed5at2 (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 5 → F i = i)
    (step : ∀ i : ℤ, 5 < i → F (i-(2)) < i ∧ F (i-(5)) < i ∧
       F i = F (i-F (i-(2))) + F (i-F (i-(5)))) : False := by
  have h0 : F (4) = 4 := seedValue init
  have h1 : F (1) = 1 := seedValue init
  have h2 : F (2) = 2 := seedValue init
  have h3 : F (5) = 5 := seedValue init
  have h4 : F (6) = 7 := traceValue step h0 h1 h2 h3
  have h5 : F (3) = 3 := seedValue init
  have h6 : F (8) = 6 := traceValue step h4 h5 h1 h3
  have h7 : F (10) = 9 := traceValue step h6 h3 h0 h3
  have h8 : F (7) = 7 := traceValue step h3 h2 h2 h3
  have h9 : F (12) = 8 := traceValue step h7 h8 h5 h3
  have h10 : F (9) = 7 := traceValue step h8 h0 h2 h3
  have h11 : F (14) = 14 := traceValue step h9 h10 h4 h8
  have h12 : F (11) = 8 := traceValue step h10 h4 h0 h0
  have h13 : F (16) = 8 := traceValue step h11 h12 h2 h6
  have h14 : F (13) = 12 := traceValue step h12 h6 h3 h8
  have h15 : F (18) = 16 := traceValue step h13 h14 h7 h4
  have h16 : F (15) = 10 := traceValue step h14 h7 h5 h4
  have h17 : F (20) = 13 := traceValue step h15 h16 h0 h7
  have h18 : F (17) = 14 := traceValue step h16 h9 h8 h10
  have h19 : F (22) = 13 := traceValue step h17 h18 h10 h6
  have h20 : F (19) = 10 := traceValue step h18 h11 h3 h3
  have h21 : F (24) = 22 := traceValue step h19 h20 h12 h11
  have h22 : F (21) = 20 := traceValue step h20 h13 h12 h14
  have h23 : F (26) = 11 := traceValue step h21 h22 h0 h4
  have h24 : F (23) = 10 := traceValue step h22 h15 h5 h8
  have h25 : F (28) = 30 := traceValue step h23 h24 h18 h15
  have invalid := (step (30) (by decide)).1
  rw [show (30:ℤ)-(2) = 28 by ring, h25] at invalid
  clear * - invalid
  omega

set_option maxHeartbeats 3500000 in
private theorem seed7at2 (F : ℤ → ℤ)
    (init : ∀ i : ℤ, 1 ≤ i → i ≤ 7 → F i = i)
    (step : ∀ i : ℤ, 7 < i → F (i-(2)) < i ∧ F (i-(7)) < i ∧
       F i = F (i-F (i-(2))) + F (i-F (i-(7)))) : False := by
  have h0 : F (7) = 7 := seedValue init
  have h1 : F (2) = 2 := seedValue init
  have h2 : F (9) = 9 := traceValue step h0 h1 h1 h0
  have h3 : F (4) = 4 := seedValue init
  have h4 : F (11) = 9 := traceValue step h2 h3 h1 h0
  have h5 : F (6) = 6 := seedValue init
  have h6 : F (13) = 11 := traceValue step h4 h5 h3 h0
  have h7 : F (1) = 1 := seedValue init
  have h8 : F (8) = 9 := traceValue step h5 h7 h1 h0
  have h9 : F (15) = 10 := traceValue step h6 h8 h3 h5
  have h10 : F (3) = 3 := seedValue init
  have h11 : F (10) = 8 := traceValue step h8 h10 h7 h0
  have h12 : F (17) = 16 := traceValue step h9 h11 h0 h2
  have h13 : F (5) = 5 := seedValue init
  have h14 : F (12) = 11 := traceValue step h11 h13 h3 h0
  have h15 : F (19) = 12 := traceValue step h12 h14 h10 h8
  have h16 : F (14) = 10 := traceValue step h14 h0 h10 h0
  have h17 : F (21) = 18 := traceValue step h15 h16 h2 h4
  have h18 : F (16) = 13 := traceValue step h16 h2 h5 h0
  have h19 : F (23) = 13 := traceValue step h17 h18 h13 h11
  have h20 : F (18) = 14 := traceValue step h18 h4 h13 h2
  have h21 : F (25) = 20 := traceValue step h19 h20 h14 h4
  have h22 : F (20) = 15 := traceValue step h20 h6 h5 h2
  have h23 : F (27) = 18 := traceValue step h21 h22 h0 h14
  have h24 : F (22) = 18 := traceValue step h22 h9 h0 h14
  have h25 : F (29) = 18 := traceValue step h23 h24 h4 h4
  have h26 : F (24) = 15 := traceValue step h24 h12 h5 h8
  have h27 : F (31) = 24 := traceValue step h25 h26 h6 h18
  have h28 : F (26) = 19 := traceValue step h26 h15 h4 h16
  have h29 : F (33) = 19 := traceValue step h27 h28 h2 h16
  have h30 : F (28) = 17 := traceValue step h28 h17 h2 h11
  have h31 : F (35) = 27 := traceValue step h29 h30 h18 h20
  have h32 : F (30) = 27 := traceValue step h30 h19 h6 h12
  have h33 : F (37) = 16 := traceValue step h31 h32 h11 h11
  have h34 : F (32) = 16 := traceValue step h32 h21 h13 h14
  have h35 : F (39) = 26 := traceValue step h33 h34 h19 h19
  have h36 : F (34) = 27 := traceValue step h34 h23 h20 h18
  have h37 : F (41) = 20 := traceValue step h35 h36 h9 h16
  have h38 : F (36) = 23 := traceValue step h36 h25 h2 h20
  have h39 : F (43) = 28 := traceValue step h37 h38 h19 h22
  have h40 : F (38) = 20 := traceValue step h38 h27 h9 h16
  have h41 : F (45) = 36 := traceValue step h39 h40 h12 h21
  have h42 : F (40) = 33 := traceValue step h40 h29 h22 h17
  have h43 : F (47) = 19 := traceValue step h41 h42 h4 h16
  have h44 : F (42) = 19 := traceValue step h42 h31 h2 h9
  have h45 : F (49) = 54 := traceValue step h43 h44 h32 h32
  have invalid := (step (51) (by decide)).1
  rw [show (51:ℤ)-(2) = 49 by ring, h45] at invalid
  clear * - invalid
  omega


/-- The exact threefold line, the upper floor endpoint, and the remaining small point above 9k/4. -/
theorem mortality_upper_boundaries {n k : ℕ} (hk : 0 < k)
    (zone : n = 3*k ∨ n = (7*k)/2 ∨ (n = 5 ∧ k = 2)) : ¬ Immortal n k := by
  intro immort
  have hkn : k ≤ n := by omega
  obtain ⟨F,init,step⟩ := extendTrajectory hkn immort
  let N := (n:ℤ)
  let K := (k:ℤ)
  change ∀ i : ℤ, 1 ≤ i → i ≤ N → F i = i at init
  change ∀ i : ℤ, N < i → F (i-K) < i ∧ F (i-N) < i ∧
      F i = F (i-F (i-K)) + F (i-F (i-N)) at step
  have kpos : 0 < K := by dsimp [K]; exact_mod_cast hk
  have hz : N = 3*K ∨ (2*N ≤ 7*K ∧ 7*K ≤ 2*N+1) ∨ (N = 5 ∧ K = 2) := by
    dsimp [N,K]; omega
  have atOne (ha : K=1) (hb : N=3) : False :=
    seed3at1 F (by simpa only [hb] using init) (by simpa only [ha,hb] using step)
  rcases hz with hn | hend | ⟨hn,hk⟩
  · by_cases h1 : K=1
    · exact atOne h1 (by omega)
    exact threeLine K (by omega) F (by simpa only [hn] using init) (by simpa only [hn] using step)
  · by_cases h1 : K=1
    · exact atOne h1 (by omega)
    by_cases h2 : K=2
    · have h7 : N=7 := by omega
      exact seed7at2 F (by simpa only [h7] using init) (by simpa only [h2,h7] using step)
    by_cases odd : K % 2 = 1
    · let q := K/2
      have he : K=2*q+1 := by dsimp [q]; omega
      have ne : N=7*q+3 := by omega
      exact upperOdd q (by omega) F (by simpa only [ne] using init) (by simpa only [he,ne] using step)
    let q := K/6
    have eqs : K=6*q ∨ K=6*q+2 ∨ K=6*q+4 := by dsimp [q]; omega
    rcases eqs with e | e | e
    · have ne : N=21*q := by omega
      exact upperSix q (by omega) F (by simpa only [ne] using init) (by simpa only [e,ne] using step)
    · have ne : N=21*q+7 := by omega
      exact upperSixTwo q (by omega) F (by simpa only [ne] using init) (by simpa only [e,ne] using step)
    · have ne : N=21*q+14 := by omega
      exact upperSixFour q (by omega) F (by simpa only [ne] using init) (by simpa only [e,ne] using step)
  · exact seed5at2 F (by simpa only [hn] using init) (by simpa only [hk,hn] using step)


private theorem smallSeven : ¬ Immortal 7 3 := by
  intro inf
  obtain ⟨f,init,st⟩ := extendTrajectory (by decide) inf
  have step : ∀ i : ℤ, 7 < i → f (i-3) < i ∧ f (i-7) < i ∧ f i = f (i-f (i-3)) + f (i-f (i-7)) := st
  have h5 : f 5 = 5 := init 5 (by decide) (by decide)
  have h1 : f 1 = 1 := init 1 (by decide) (by decide)
  have h3 : f 3 = 3 := init 3 (by decide) (by decide)
  have h7 : f 7 = 7 := init 7 (by decide) (by decide)
  have h8 : f 8 = 10 := evalRow (i := (8 : ℤ)) step (by decide) h5 h1 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 : f 4 = 4 := init 4 (by decide) (by decide)
  have h11 : f 11 = 8 := evalRow (i := (11 : ℤ)) step (by decide) h8 h4 h1 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 : f 6 = 6 := init 6 (by decide) (by decide)
  have h14 : f 14 = 13 := evalRow (i := (14 : ℤ)) step (by decide) h11 h7 h6 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : f 10 = 10 := evalRow (i := (10 : ℤ)) step (by decide) h7 h3 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h17 : f 17 = 11 := evalRow (i := (17 : ℤ)) step (by decide) h14 h10 h4 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 : f 13 = 10 := evalRow (i := (13 : ℤ)) step (by decide) h10 h6 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 : f 2 = 2 := init 2 (by decide) (by decide)
  have h9 : f 9 = 10 := evalRow (i := (9 : ℤ)) step (by decide) h6 h2 h3 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 : f 20 = 20 := evalRow (i := (20 : ℤ)) step (by decide) h17 h13 h9 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h16 : f 16 = 12 := evalRow (i := (16 : ℤ)) step (by decide) h13 h9 h6 h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 : f 23 = 11 := evalRow (i := (23 : ℤ)) step (by decide) h20 h16 h3 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 : f 12 = 9 := evalRow (i := (12 : ℤ)) step (by decide) h9 h5 h2 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h19 : f 19 = 17 := evalRow (i := (19 : ℤ)) step (by decide) h16 h12 h7 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15 : f 15 = 11 := evalRow (i := (15 : ℤ)) step (by decide) h12 h8 h6 h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h26 : f 26 = 21 := evalRow (i := (26 : ℤ)) step (by decide) h23 h19 h15 h9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h22 : f 22 = 13 := evalRow (i := (22 : ℤ)) step (by decide) h19 h15 h5 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h29 : f 29 = 22 := evalRow (i := (29 : ℤ)) step (by decide) h26 h22 h8 h16 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h18 : f 18 = 17 := evalRow (i := (18 : ℤ)) step (by decide) h15 h11 h7 h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h25 : f 25 = 19 := evalRow (i := (25 : ℤ)) step (by decide) h22 h18 h12 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32 : f 32 = 20 := evalRow (i := (32 : ℤ)) step (by decide) h29 h25 h10 h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : f 21 = 14 := evalRow (i := (21 : ℤ)) step (by decide) h18 h14 h4 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h28 : f 28 = 23 := evalRow (i := (28 : ℤ)) step (by decide) h25 h21 h9 h14 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h35 : f 35 = 20 := evalRow (i := (35 : ℤ)) step (by decide) h32 h28 h15 h12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h24 : f 24 = 20 := evalRow (i := (24 : ℤ)) step (by decide) h21 h17 h10 h13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 : f 31 = 18 := evalRow (i := (31 : ℤ)) step (by decide) h28 h24 h8 h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h38 : f 38 = 37 := evalRow (i := (38 : ℤ)) step (by decide) h35 h31 h18 h20 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h27 : f 27 = 14 := evalRow (i := (27 : ℤ)) step (by decide) h24 h20 h7 h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h34 : f 34 = 32 := evalRow (i := (34 : ℤ)) step (by decide) h31 h27 h16 h20 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h41 : f 41 = 14 := evalRow (i := (41 : ℤ)) step (by decide) h38 h34 h4 h9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 : f 30 = 29 := evalRow (i := (30 : ℤ)) step (by decide) h27 h23 h16 h19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h37 : f 37 = 15 := evalRow (i := (37 : ℤ)) step (by decide) h34 h30 h5 h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h44 : f 44 = 51 := evalRow (i := (44 : ℤ)) step (by decide) h41 h37 h30 h29 (by decide) (by decide) (by decide) (by decide) (by decide)
  have bad := (step 47 (by decide)).1
  change f 44 < 47 at bad
  rw [h44] at bad
  exact (by decide : ¬ (51 : ℤ) < 47) bad




/-- Every identity-seeded recurrence with 9k/4 < n ≤ 7k/2 has a forbidden parent
index. The two sides of 3k use different evaluations, and the boundary trace is
handled separately. These arguments give upper bounds on lifetimes. -/
theorem upper_band {n k : ℕ} (hk : 0 < k) (lo : 9*k < 4*n) (hi : 2*n ≤ 7*k) :
    ¬ Immortal n k := by
  by_cases endpt : n = 3*k ∨ n = (7*k)/2 ∨ (n = 5 ∧ k = 2)
  · exact mortality_upper_boundaries hk endpt
  by_cases small : n = 7 ∧ k = 3
  · obtain ⟨rfl,rfl⟩ := small
    exact smallSeven
  have klarge : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at * <;> omega
  have gap : 2*k+2 ≤ n := by
    by_cases four : 4 ≤ k
    · omega
    have three : k=3 := by omega
    subst k
    norm_num at *
    omega
  intro immort
  obtain ⟨F,init,step⟩ := extendTrajectory (by omega) immort
  by_cases a : 2*n ≤ 5*k
  · exact aboveTwo n k (by omega) (by omega) (by omega) F init step
  by_cases b : n < 3*k
  · exact belowThree n k (by omega) (by omega) (by omega) F init step
  exact aboveThree n k (by omega) (by omega) (by omega) F init step

end HofstadterMortality

namespace OMA.R_oeis_a240821_R3

open OMA.S_oeis_a240821

/-- Mortality on the interval from 3/2 to 9/4, excluding the prospective immortal line. -/
def H1 : Prop := ∀ n k : ℕ, 0 < k → 3*k ≤ 2*n → 4*n ≤ 9*k → n ≠ 2*k → ¬ Immortal n k

/-- The original classification on the two exterior ranges and on the line n=2k. -/
def H2 : Prop := ∀ n k : ℕ, 1 ≤ k → k ≤ n → (2*n < 3*k ∨ 7*k < 2*n ∨ n = 2*k) →
  (Immortal n k ↔ n = 2*k ∨ n = 4*k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240821.main := by
  intro lower rest n k hk hkn
  by_cases exterior : 2*n < 3*k ∨ 7*k < 2*n ∨ n = 2*k
  · exact rest n k hk hkn exterior
  have missing : ¬ Immortal n k := by
    by_cases left : 4*n ≤ 9*k
    · exact lower n k hk (by omega) left (by omega)
    · exact HofstadterMortality.upper_band hk (by omega) (by omega)
  constructor
  · intro h; exact (missing h).elim
  · intro h; omega

end OMA.R_oeis_a240821_R3
