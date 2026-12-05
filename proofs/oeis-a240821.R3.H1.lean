import OMAReductions.R_oeis_a240821_R3

/-! The intervals (3/2,11/7), [11/7,5/3) and (5/3,7/4) have affine recurrence certificates.
On the first two intervals the obstructing term has index `n+5k`. On the last it has index `4n+6k`.
The boundary ratios 3/2 and 5/3 use direct dilations of the finite (3,2) and (5,3) calculations. -/

namespace HofstadterMiddle
open OMA.S_oeis_a240821

private theorem evalStep {n k : ℕ} {f : ℕ → ℕ}
    (step : ∀ i, n < i → f i = f (i-f (i-k)) + f (i-f (i-n)))
    {i a b x y A B X Y t : ℕ} (hni : n < i)
    (ha : f a=A) (hb : f b=B) (hx : f x=X) (hy : f y=Y)
    (ia : i-k=a) (ib : i-n=b) (ix : i-A=x) (iy : i-B=y) (v : X+Y=t) : f i=t := by
  rw [step i hni,ia,ib,ha,hb,ix,iy,hx,hy,v]


set_option maxHeartbeats 6000000 in
theorem cell1 (n k : ℕ) (hk : 0 < k) (lo : 3*k < 2*n) (hi : 7*n < 11*k) : ¬ Immortal n k := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have hp1p0 : f (n) = n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p1 : f (k) = k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp1p1 : f (n+k) = n+k := by
    apply evalStep (i := n+k) step (by clear * - hk lo hi; omega) hp1p0 hp0p1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p2 : f (2*k-n) = 2*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p2 : f (2*k) = n+k := by
    apply evalStep (i := 2*k) step (by clear * - hk lo hi; omega) hp0p1 hm1p2 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p2 : f (n+2*k) = 2*k := by
    apply evalStep (i := n+2*k) step (by clear * - hk lo hi; omega) hp1p1 hp0p2 hp0p1 hp0p1 <;> (clear * - hk lo hi; omega)
  have hm1p3 : f (3*k-n) = 3*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p3 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hk lo hi; omega) hp0p2 hm1p3 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p3 : f (n+3*k) = 2*n+2*k := by
    apply evalStep (i := n+3*k) step (by clear * - hk lo hi; omega) hp1p2 hp0p3 hp1p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hm2p4 : f (4*k-2*n) = 4*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p4 : f (4*k-n) = n+k := by
    apply evalStep (i := 4*k-n) step (by clear * - hk lo hi; omega) hm1p3 hm2p4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p4 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hk lo hi; omega) hp0p3 hm1p4 hp0p2 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp1p4 : f (n+4*k) = 2*k := by
    apply evalStep (i := n+4*k) step (by clear * - hk lo hi; omega) hp1p3 hp0p4 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm3p5 : f (5*k-3*n) = 5*k-3*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm2p5 : f (5*k-2*n) = n+k := by
    apply evalStep (i := 5*k-2*n) step (by clear * - hk lo hi; omega) hm2p4 hm3p5 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p5 : f (5*k-n) = 8*k-4*n := by
    apply evalStep (i := 5*k-n) step (by clear * - hk lo hi; omega) hm1p4 hm2p5 hm2p4 hm2p4 <;> (clear * - hk lo hi; omega)
  have hp4m5 : f (4*n-5*k) = 4*n-5*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m4 : f (3*n-4*k) = 3*n-4*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m4 : f (4*n-4*k) = n+k := by
    apply evalStep (i := 4*n-4*k) step (by clear * - hk lo hi; omega) hp4m5 hp3m4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2m3 : f (2*n-3*k) = 2*n-3*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m3 : f (3*n-3*k) = n+k := by
    apply evalStep (i := 3*n-3*k) step (by clear * - hk lo hi; omega) hp3m4 hp2m3 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m3 : f (4*n-3*k) = 6*n-8*k := by
    apply evalStep (i := 4*n-3*k) step (by clear * - hk lo hi; omega) hp4m4 hp3m3 hp3m4 hp3m4 <;> (clear * - hk lo hi; omega)
  have hp0p5 : f (5*k) = 6*n-7*k := by
    apply evalStep (i := 5*k) step (by clear * - hk lo hi; omega) hp0p4 hm1p5 hp0p1 hp4m3 <;> (clear * - hk lo hi; omega)
  have hm5p9 : f (9*k-5*n) = 9*k-5*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p10 : f (10*k-6*n) = 10*k-6*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm5p10 : f (10*k-5*n) = n+k := by
    apply evalStep (i := 10*k-5*n) step (by clear * - hk lo hi; omega) hm5p9 hm6p10 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm7p11 : f (11*k-7*n) = 11*k-7*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p11 : f (11*k-6*n) = n+k := by
    apply evalStep (i := 11*k-6*n) step (by clear * - hk lo hi; omega) hm6p10 hm7p11 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p11 : f (11*k-5*n) = 20*k-12*n := by
    apply evalStep (i := 11*k-5*n) step (by clear * - hk lo hi; omega) hm5p10 hm6p11 hm6p10 hm6p10 <;> (clear * - hk lo hi; omega)
  have hm7p12 : f (12*k-7*n) = 12*k-7*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p12 : f (12*k-6*n) = 11*k-6*n := by
    apply evalStep (i := 12*k-6*n) step (by clear * - hk lo hi; omega) hm6p11 hm7p12 hm7p11 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp7m10 : f (7*n-10*k) = 7*n-10*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp6m9 : f (6*n-9*k) = 6*n-9*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp7m9 : f (7*n-9*k) = n+k := by
    apply evalStep (i := 7*n-9*k) step (by clear * - hk lo hi; omega) hp7m10 hp6m9 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp6m8 : f (6*n-8*k) = 6*n-8*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp7m8 : f (7*n-8*k) = 7*n-9*k := by
    apply evalStep (i := 7*n-8*k) step (by clear * - hk lo hi; omega) hp7m9 hp6m8 hp6m9 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p12 : f (12*k-5*n) = 8*n-8*k := by
    apply evalStep (i := 12*k-5*n) step (by clear * - hk lo hi; omega) hm5p11 hm6p12 hp7m8 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp1p5 : f (n+5*k) = 10*n-6*k := by
    apply evalStep (i := n+5*k) step (by clear * - hk lo hi; omega) hp1p4 hp0p5 hp1p3 hm5p12 <;> (clear * - hk lo hi; omega)
  have safety := (rec (n+6*k) (by clear * - hk lo hi; omega)).1
  rw [show n+6*k-k = n+5*k by clear * - hk lo hi; omega,hp1p5] at safety
  clear * - hk lo hi safety
  omega

set_option maxHeartbeats 6000000 in
theorem cell2 (n k : ℕ) (hk : 0 < k) (lo : 11*k ≤ 7*n) (hi : 3*n < 5*k) : ¬ Immortal n k := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have hp1p0 : f (n) = n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p1 : f (k) = k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp1p1 : f (n+k) = n+k := by
    apply evalStep (i := n+k) step (by clear * - hk lo hi; omega) hp1p0 hp0p1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p2 : f (2*k-n) = 2*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p2 : f (2*k) = n+k := by
    apply evalStep (i := 2*k) step (by clear * - hk lo hi; omega) hp0p1 hm1p2 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p2 : f (n+2*k) = 2*k := by
    apply evalStep (i := n+2*k) step (by clear * - hk lo hi; omega) hp1p1 hp0p2 hp0p1 hp0p1 <;> (clear * - hk lo hi; omega)
  have hm1p3 : f (3*k-n) = 3*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p3 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hk lo hi; omega) hp0p2 hm1p3 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p3 : f (n+3*k) = 2*n+2*k := by
    apply evalStep (i := n+3*k) step (by clear * - hk lo hi; omega) hp1p2 hp0p3 hp1p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hm2p4 : f (4*k-2*n) = 4*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p4 : f (4*k-n) = n+k := by
    apply evalStep (i := 4*k-n) step (by clear * - hk lo hi; omega) hm1p3 hm2p4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p4 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hk lo hi; omega) hp0p3 hm1p4 hp0p2 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp1p4 : f (n+4*k) = 2*k := by
    apply evalStep (i := n+4*k) step (by clear * - hk lo hi; omega) hp1p3 hp0p4 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm3p5 : f (5*k-3*n) = 5*k-3*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm2p5 : f (5*k-2*n) = n+k := by
    apply evalStep (i := 5*k-2*n) step (by clear * - hk lo hi; omega) hm2p4 hm3p5 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p5 : f (5*k-n) = 8*k-4*n := by
    apply evalStep (i := 5*k-n) step (by clear * - hk lo hi; omega) hm1p4 hm2p5 hm2p4 hm2p4 <;> (clear * - hk lo hi; omega)
  have hp4m5 : f (4*n-5*k) = 4*n-5*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m4 : f (3*n-4*k) = 3*n-4*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m4 : f (4*n-4*k) = n+k := by
    apply evalStep (i := 4*n-4*k) step (by clear * - hk lo hi; omega) hp4m5 hp3m4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2m3 : f (2*n-3*k) = 2*n-3*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m3 : f (3*n-3*k) = n+k := by
    apply evalStep (i := 3*n-3*k) step (by clear * - hk lo hi; omega) hp3m4 hp2m3 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m3 : f (4*n-3*k) = 6*n-8*k := by
    apply evalStep (i := 4*n-3*k) step (by clear * - hk lo hi; omega) hp4m4 hp3m3 hp3m4 hp3m4 <;> (clear * - hk lo hi; omega)
  have hp0p5 : f (5*k) = 6*n-7*k := by
    apply evalStep (i := 5*k) step (by clear * - hk lo hi; omega) hp0p4 hm1p5 hp0p1 hp4m3 <;> (clear * - hk lo hi; omega)
  have hm5p9 : f (9*k-5*n) = 9*k-5*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p10 : f (10*k-6*n) = 10*k-6*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm5p10 : f (10*k-5*n) = n+k := by
    apply evalStep (i := 10*k-5*n) step (by clear * - hk lo hi; omega) hm5p9 hm6p10 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm6p11 : f (11*k-6*n) = 11*k-6*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm5p11 : f (11*k-5*n) = 10*k-5*n := by
    apply evalStep (i := 11*k-5*n) step (by clear * - hk lo hi; omega) hm5p10 hm6p11 hm6p10 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm7p12 : f (12*k-7*n) = 12*k-7*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm6p12 : f (12*k-6*n) = n+k := by
    apply evalStep (i := 12*k-6*n) step (by clear * - hk lo hi; omega) hm6p11 hm7p12 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p12 : f (12*k-5*n) = 12*k-5*n := by
    apply evalStep (i := 12*k-5*n) step (by clear * - hk lo hi; omega) hm5p11 hm6p12 hp0p2 hm6p11 <;> (clear * - hk lo hi; omega)
  have hp1p5 : f (n+5*k) = 14*k-3*n := by
    apply evalStep (i := n+5*k) step (by clear * - hk lo hi; omega) hp1p4 hp0p5 hp1p3 hm5p12 <;> (clear * - hk lo hi; omega)
  have safety := (rec (n+6*k) (by clear * - hk lo hi; omega)).1
  rw [show n+6*k-k = n+5*k by clear * - hk lo hi; omega,hp1p5] at safety
  clear * - hk lo hi safety
  omega

set_option maxHeartbeats 6000000 in
theorem cell3 (n k : ℕ) (hk : 0 < k) (lo : 5*k < 3*n) (hi : 4*n < 7*k) : ¬ Immortal n k := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have hp4m6 : f (4*n-6*k) = 4*n-6*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m5 : f (3*n-5*k) = 3*n-5*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p1 : f (k) = k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp1p0 : f (n) = n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m5 : f (4*n-5*k) = n+k := by
    apply evalStep (i := 4*n-5*k) step (by clear * - hk lo hi; omega) hp4m6 hp3m5 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3m4 : f (3*n-4*k) = 3*n-4*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp4m4 : f (4*n-4*k) = 4*n-5*k := by
    apply evalStep (i := 4*n-4*k) step (by clear * - hk lo hi; omega) hp4m5 hp3m4 hp3m5 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2m3 : f (2*n-3*k) = 2*n-3*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m3 : f (3*n-3*k) = n+k := by
    apply evalStep (i := 3*n-3*k) step (by clear * - hk lo hi; omega) hp3m4 hp2m3 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p2 : f (2*k-n) = 2*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p2 : f (2*k) = n+k := by
    apply evalStep (i := 2*k) step (by clear * - hk lo hi; omega) hp0p1 hm1p2 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m3 : f (4*n-3*k) = 4*n-3*k := by
    apply evalStep (i := 4*n-3*k) step (by clear * - hk lo hi; omega) hp4m4 hp3m3 hp0p2 hp3m4 <;> (clear * - hk lo hi; omega)
  have hp2m2 : f (2*n-2*k) = 2*n-2*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp3m2 : f (3*n-2*k) = 3*n-3*k := by
    apply evalStep (i := 3*n-2*k) step (by clear * - hk lo hi; omega) hp3m3 hp2m2 hp2m3 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p1 : f (n+k) = n+k := by
    apply evalStep (i := n+k) step (by clear * - hk lo hi; omega) hp1p0 hp0p1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4m2 : f (4*n-2*k) = n+2*k := by
    apply evalStep (i := 4*n-2*k) step (by clear * - hk lo hi; omega) hp4m3 hp3m2 hp0p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp1m1 : f (n-k) = n-k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp2m1 : f (2*n-k) = n+k := by
    apply evalStep (i := 2*n-k) step (by clear * - hk lo hi; omega) hp2m2 hp1m1 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3m1 : f (3*n-k) = 3*n-k := by
    apply evalStep (i := 3*n-k) step (by clear * - hk lo hi; omega) hp3m2 hp2m1 hp0p2 hp2m2 <;> (clear * - hk lo hi; omega)
  have hp4m1 : f (4*n-k) = 2*n+k := by
    apply evalStep (i := 4*n-k) step (by clear * - hk lo hi; omega) hp4m2 hp3m1 hp3m3 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2p0 : f (2*n) = 2*n-k := by
    apply evalStep (i := 2*n) step (by clear * - hk lo hi; omega) hp2m1 hp1p0 hp1m1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3p0 : f (3*n) = n+2*k := by
    apply evalStep (i := 3*n) step (by clear * - hk lo hi; omega) hp3m1 hp2p0 hp0p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp4p0 : f (4*n) = 4*n-2*k := by
    apply evalStep (i := 4*n) step (by clear * - hk lo hi; omega) hp4m1 hp3p0 hp2m1 hp3m2 <;> (clear * - hk lo hi; omega)
  have hp2p1 : f (2*n+k) = 2*n+k := by
    apply evalStep (i := 2*n+k) step (by clear * - hk lo hi; omega) hp2p0 hp1p1 hp0p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp3p1 : f (3*n+k) = 2*n+k := by
    apply evalStep (i := 3*n+k) step (by clear * - hk lo hi; omega) hp3p0 hp2p1 hp2m1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p3 : f (3*k-n) = 3*k-n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp0p3 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hk lo hi; omega) hp0p2 hm1p3 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp4p1 : f (4*n+k) = 2*n+k := by
    apply evalStep (i := 4*n+k) step (by clear * - hk lo hi; omega) hp4p0 hp3p1 hp0p3 hp2p0 <;> (clear * - hk lo hi; omega)
  have hp1p2 : f (n+2*k) = 2*k := by
    apply evalStep (i := n+2*k) step (by clear * - hk lo hi; omega) hp1p1 hp0p2 hp0p1 hp0p1 <;> (clear * - hk lo hi; omega)
  have hp2p2 : f (2*n+2*k) = 2*n := by
    apply evalStep (i := 2*n+2*k) step (by clear * - hk lo hi; omega) hp2p1 hp1p2 hp0p1 hp2p0 <;> (clear * - hk lo hi; omega)
  have hp3p2 : f (3*n+2*k) = n+3*k := by
    apply evalStep (i := 3*n+2*k) step (by clear * - hk lo hi; omega) hp3p1 hp2p2 hp1p1 hp1p2 <;> (clear * - hk lo hi; omega)
  have hp4p2 : f (4*n+2*k) = 5*n := by
    apply evalStep (i := 4*n+2*k) step (by clear * - hk lo hi; omega) hp4p1 hp3p2 hp2p1 hp3m1 <;> (clear * - hk lo hi; omega)
  have hp1p3 : f (n+3*k) = 2*n+2*k := by
    apply evalStep (i := n+3*k) step (by clear * - hk lo hi; omega) hp1p2 hp0p3 hp1p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp2p3 : f (2*n+3*k) = 3*k := by
    apply evalStep (i := 2*n+3*k) step (by clear * - hk lo hi; omega) hp2p2 hp1p3 hp0p3 hp0p1 <;> (clear * - hk lo hi; omega)
  have hp3p3 : f (3*n+3*k) = 3*n+k := by
    apply evalStep (i := 3*n+3*k) step (by clear * - hk lo hi; omega) hp3p2 hp2p3 hp2p0 hp3p0 <;> (clear * - hk lo hi; omega)
  have hp4p3 : f (4*n+3*k) = 5*k-n := by
    apply evalStep (i := 4*n+3*k) step (by clear * - hk lo hi; omega) hp4p2 hp3p3 hm1p3 hp1p2 <;> (clear * - hk lo hi; omega)
  have hm2p4 : f (4*k-2*n) = 4*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p4 : f (4*k-n) = n+k := by
    apply evalStep (i := 4*k-n) step (by clear * - hk lo hi; omega) hm1p3 hm2p4 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p4 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hk lo hi; omega) hp0p3 hm1p4 hp0p2 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp1p4 : f (n+4*k) = 2*k := by
    apply evalStep (i := n+4*k) step (by clear * - hk lo hi; omega) hp1p3 hp0p4 hm1p2 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp2p4 : f (2*n+4*k) = 4*n+k := by
    apply evalStep (i := 2*n+4*k) step (by clear * - hk lo hi; omega) hp2p3 hp1p4 hp2p1 hp2p2 <;> (clear * - hk lo hi; omega)
  have hp3p4 : f (3*n+4*k) = 5*k-n := by
    apply evalStep (i := 3*n+4*k) step (by clear * - hk lo hi; omega) hp3p3 hp2p4 hp0p3 hm1p3 <;> (clear * - hk lo hi; omega)
  have hp5m7 : f (5*n-7*k) = 5*n-7*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp5m6 : f (5*n-6*k) = n+k := by
    apply evalStep (i := 5*n-6*k) step (by clear * - hk lo hi; omega) hp5m7 hp4m6 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp5m5 : f (5*n-5*k) = 8*n-12*k := by
    apply evalStep (i := 5*n-5*k) step (by clear * - hk lo hi; omega) hp5m6 hp4m5 hp4m6 hp4m6 <;> (clear * - hk lo hi; omega)
  have hm3p6 : f (6*k-3*n) = 6*k-3*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm4p7 : f (7*k-4*n) = 7*k-4*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm3p7 : f (7*k-3*n) = n+k := by
    apply evalStep (i := 7*k-3*n) step (by clear * - hk lo hi; omega) hm3p6 hm4p7 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm4p8 : f (8*k-4*n) = 8*k-4*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm3p8 : f (8*k-3*n) = 7*k-3*n := by
    apply evalStep (i := 8*k-3*n) step (by clear * - hk lo hi; omega) hm3p7 hm4p8 hm4p7 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp5m4 : f (5*n-4*k) = 8*k-2*n := by
    apply evalStep (i := 5*n-4*k) step (by clear * - hk lo hi; omega) hp5m5 hp4m4 hm3p8 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp7m11 : f (7*n-11*k) = 7*n-11*k := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hp5m3 : f (5*n-3*k) = 8*n-11*k := by
    apply evalStep (i := 5*n-3*k) step (by clear * - hk lo hi; omega) hp5m4 hp4m3 hp7m11 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm5p9 : f (9*k-5*n) = 9*k-5*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm4p9 : f (9*k-4*n) = n+k := by
    apply evalStep (i := 9*k-4*n) step (by clear * - hk lo hi; omega) hm4p8 hm5p9 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm3p9 : f (9*k-3*n) = 9*k-3*n := by
    apply evalStep (i := 9*k-3*n) step (by clear * - hk lo hi; omega) hm3p8 hm4p9 hp0p2 hm4p8 <;> (clear * - hk lo hi; omega)
  have hp5m2 : f (5*n-2*k) = n+4*k := by
    apply evalStep (i := 5*n-2*k) step (by clear * - hk lo hi; omega) hp5m3 hp4m2 hm3p9 hp4m4 <;> (clear * - hk lo hi; omega)
  have hp5m1 : f (5*n-k) = 4*n-2*k := by
    apply evalStep (i := 5*n-k) step (by clear * - hk lo hi; omega) hp5m2 hp4m1 hp4m5 hp3m2 <;> (clear * - hk lo hi; omega)
  have hp4p4 : f (4*n+4*k) = 8*n-4*k := by
    apply evalStep (i := 4*n+4*k) step (by clear * - hk lo hi; omega) hp4p3 hp3p4 hp5m1 hp5m1 <;> (clear * - hk lo hi; omega)
  have hm2p5 : f (5*k-2*n) = 5*k-2*n := init _ (by clear * - hk lo hi; omega) (by clear * - hk lo hi; omega)
  have hm1p5 : f (5*k-n) = 4*k-n := by
    apply evalStep (i := 5*k-n) step (by clear * - hk lo hi; omega) hm1p4 hm2p5 hm2p4 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp0p5 : f (5*k) = n+2*k := by
    apply evalStep (i := 5*k) step (by clear * - hk lo hi; omega) hp0p4 hm1p5 hp0p1 hp1p1 <;> (clear * - hk lo hi; omega)
  have hp1p5 : f (n+5*k) = 2*n+4*k := by
    apply evalStep (i := n+5*k) step (by clear * - hk lo hi; omega) hp1p4 hp0p5 hp1p3 hp0p3 <;> (clear * - hk lo hi; omega)
  have hp2p5 : f (2*n+5*k) = 5*k-2*n := by
    apply evalStep (i := 2*n+5*k) step (by clear * - hk lo hi; omega) hp2p4 hp1p5 hm2p4 hp0p1 <;> (clear * - hk lo hi; omega)
  have hp5p0 : f (5*n) = 4*k := by
    apply evalStep (i := 5*n) step (by clear * - hk lo hi; omega) hp5m1 hp4p0 hp1p2 hp1p2 <;> (clear * - hk lo hi; omega)
  have hp3p5 : f (3*n+5*k) = 4*n+2*k := by
    apply evalStep (i := 3*n+5*k) step (by clear * - hk lo hi; omega) hp3p4 hp2p5 hp4p0 hp5p0 <;> (clear * - hk lo hi; omega)
  have hp4p5 : f (4*n+5*k) = n+3*k := by
    apply evalStep (i := 4*n+5*k) step (by clear * - hk lo hi; omega) hp4p4 hp3p5 hm4p9 hp0p3 <;> (clear * - hk lo hi; omega)
  have hm2p6 : f (6*k-2*n) = n+k := by
    apply evalStep (i := 6*k-2*n) step (by clear * - hk lo hi; omega) hm2p5 hm3p6 hp0p1 hp1p0 <;> (clear * - hk lo hi; omega)
  have hm1p6 : f (6*k-n) = 6*k-n := by
    apply evalStep (i := 6*k-n) step (by clear * - hk lo hi; omega) hm1p5 hm2p6 hp0p2 hm2p5 <;> (clear * - hk lo hi; omega)
  have hp0p6 : f (6*k) = 2*n+k := by
    apply evalStep (i := 6*k) step (by clear * - hk lo hi; omega) hp0p5 hm1p6 hm1p4 hp1p0 <;> (clear * - hk lo hi; omega)
  have hp1p6 : f (n+6*k) = 6*k-2*n := by
    apply evalStep (i := n+6*k) step (by clear * - hk lo hi; omega) hp1p5 hp0p6 hm1p2 hm1p5 <;> (clear * - hk lo hi; omega)
  have hp2p6 : f (2*n+6*k) = 6*n-k := by
    apply evalStep (i := 2*n+6*k) step (by clear * - hk lo hi; omega) hp2p5 hp1p6 hp4p1 hp4p0 <;> (clear * - hk lo hi; omega)
  have hp3p6 : f (3*n+6*k) = 2*n+2*k := by
    apply evalStep (i := 3*n+6*k) step (by clear * - hk lo hi; omega) hp3p5 hp2p6 hm1p4 hm3p7 <;> (clear * - hk lo hi; omega)
  have hp4p6 : f (4*n+6*k) = 7*n+2*k := by
    apply evalStep (i := 4*n+6*k) step (by clear * - hk lo hi; omega) hp4p5 hp3p6 hp3p3 hp2p4 <;> (clear * - hk lo hi; omega)
  have safety := (rec (4*n+7*k) (by clear * - hk lo hi; omega)).1
  rw [show 4*n+7*k-k = 4*n+6*k by clear * - hk lo hi; omega,hp4p6] at safety
  clear * - hk lo hi safety
  omega

set_option maxHeartbeats 3000000 in
private theorem threeHalves (d : ℕ) (hd : 0 < d) : ¬ Immortal (3*d) (2*d) := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have h2 : f (2*d) = 2*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h1 : f (1*d) = 1*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h3 : f (3*d) = 3*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h4 : f (4*d) = 5*d := by
    apply evalStep (i := 4*d) step (by clear * - hd; omega) h2 h1 h2 h3 <;> (clear * - hd; omega)
  have h6 : f (6*d) = 4*d := by
    apply evalStep (i := 6*d) step (by clear * - hd; omega) h4 h3 h1 h3 <;> (clear * - hd; omega)
  have h5 : f (5*d) = 5*d := by
    apply evalStep (i := 5*d) step (by clear * - hd; omega) h3 h2 h2 h3 <;> (clear * - hd; omega)
  have h8 : f (8*d) = 8*d := by
    apply evalStep (i := 8*d) step (by clear * - hd; omega) h6 h5 h4 h3 <;> (clear * - hd; omega)
  have h7 : f (7*d) = 4*d := by
    apply evalStep (i := 7*d) step (by clear * - hd; omega) h5 h4 h2 h2 <;> (clear * - hd; omega)
  have h10 : f (10*d) = 6*d := by
    apply evalStep (i := 10*d) step (by clear * - hd; omega) h8 h7 h2 h6 <;> (clear * - hd; omega)
  have h9 : f (9*d) = 10*d := by
    apply evalStep (i := 9*d) step (by clear * - hd; omega) h7 h6 h5 h5 <;> (clear * - hd; omega)
  have h12 : f (12*d) = 6*d := by
    apply evalStep (i := 12*d) step (by clear * - hd; omega) h10 h9 h6 h2 <;> (clear * - hd; omega)
  have h11 : f (11*d) = 4*d := by
    apply evalStep (i := 11*d) step (by clear * - hd; omega) h9 h8 h1 h3 <;> (clear * - hd; omega)
  have h14 : f (14*d) = 14*d := by
    apply evalStep (i := 14*d) step (by clear * - hd; omega) h12 h11 h8 h10 <;> (clear * - hd; omega)
  have h13 : f (13*d) = 14*d := by
    apply evalStep (i := 13*d) step (by clear * - hd; omega) h11 h10 h9 h7 <;> (clear * - hd; omega)
  have h16 : f (16*d) = 4*d := by
    apply evalStep (i := 16*d) step (by clear * - hd; omega) h14 h13 h2 h2 <;> (clear * - hd; omega)
  have h15 : f (15*d) = 11*d := by
    apply evalStep (i := 15*d) step (by clear * - hd; omega) h13 h12 h1 h9 <;> (clear * - hd; omega)
  have h18 : f (18*d) = 18*d := by
    apply evalStep (i := 18*d) step (by clear * - hd; omega) h16 h15 h14 h7 <;> (clear * - hd; omega)
  have h17 : f (17*d) = 7*d := by
    apply evalStep (i := 17*d) step (by clear * - hd; omega) h15 h14 h6 h3 <;> (clear * - hd; omega)
  have h20 : f (20*d) = 16*d := by
    apply evalStep (i := 20*d) step (by clear * - hd; omega) h18 h17 h2 h13 <;> (clear * - hd; omega)
  have h19 : f (19*d) = 17*d := by
    apply evalStep (i := 19*d) step (by clear * - hd; omega) h17 h16 h12 h15 <;> (clear * - hd; omega)
  have h22 : f (22*d) = 9*d := by
    apply evalStep (i := 22*d) step (by clear * - hd; omega) h20 h19 h6 h5 <;> (clear * - hd; omega)
  have h21 : f (21*d) = 8*d := by
    apply evalStep (i := 21*d) step (by clear * - hd; omega) h19 h18 h4 h3 <;> (clear * - hd; omega)
  have h24 : f (24*d) = 15*d := by
    apply evalStep (i := 24*d) step (by clear * - hd; omega) h22 h21 h15 h16 <;> (clear * - hd; omega)
  have h23 : f (23*d) = 15*d := by
    apply evalStep (i := 23*d) step (by clear * - hd; omega) h21 h20 h15 h7 <;> (clear * - hd; omega)
  have h26 : f (26*d) = 8*d := by
    apply evalStep (i := 26*d) step (by clear * - hd; omega) h24 h23 h11 h11 <;> (clear * - hd; omega)
  have h25 : f (25*d) = 10*d := by
    apply evalStep (i := 25*d) step (by clear * - hd; omega) h23 h22 h10 h16 <;> (clear * - hd; omega)
  have h28 : f (28*d) = 34*d := by
    apply evalStep (i := 28*d) step (by clear * - hd; omega) h26 h25 h20 h18 <;> (clear * - hd; omega)
  have safety := (rec (30*d) (by clear * - hd; omega)).1
  rw [show 30*d-2*d = 28*d by omega,h28] at safety
  clear * - safety hd
  omega

set_option maxHeartbeats 3000000 in
private theorem fiveThirds (d : ℕ) (hd : 0 < d) : ¬ Immortal (5*d) (3*d) := by
  rintro ⟨f, init, rec⟩
  have step := fun i hi => (rec i hi).2.2
  have h5 : f (5*d) = 5*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h3 : f (3*d) = 3*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h8 : f (8*d) = 8*d := by
    apply evalStep (i := 8*d) step (by clear * - hd; omega) h5 h3 h3 h5 <;> (clear * - hd; omega)
  have h1 : f (1*d) = 1*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h6 : f (6*d) = 8*d := by
    apply evalStep (i := 6*d) step (by clear * - hd; omega) h3 h1 h3 h5 <;> (clear * - hd; omega)
  have h11 : f (11*d) = 6*d := by
    apply evalStep (i := 11*d) step (by clear * - hd; omega) h8 h6 h3 h3 <;> (clear * - hd; omega)
  have h4 : f (4*d) = 4*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h9 : f (9*d) = 6*d := by
    apply evalStep (i := 9*d) step (by clear * - hd; omega) h6 h4 h1 h5 <;> (clear * - hd; omega)
  have h14 : f (14*d) = 16*d := by
    apply evalStep (i := 14*d) step (by clear * - hd; omega) h11 h9 h8 h8 <;> (clear * - hd; omega)
  have h2 : f (2*d) = 2*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h7 : f (7*d) = 8*d := by
    apply evalStep (i := 7*d) step (by clear * - hd; omega) h4 h2 h3 h5 <;> (clear * - hd; omega)
  have h12 : f (12*d) = 12*d := by
    apply evalStep (i := 12*d) step (by clear * - hd; omega) h9 h7 h6 h4 <;> (clear * - hd; omega)
  have h17 : f (17*d) = 6*d := by
    apply evalStep (i := 17*d) step (by clear * - hd; omega) h14 h12 h1 h5 <;> (clear * - hd; omega)
  have h10 : f (10*d) = 7*d := by
    apply evalStep (i := 10*d) step (by clear * - hd; omega) h7 h5 h2 h5 <;> (clear * - hd; omega)
  have h15 : f (15*d) = 11*d := by
    apply evalStep (i := 15*d) step (by clear * - hd; omega) h12 h10 h3 h8 <;> (clear * - hd; omega)
  have h20 : f (20*d) = 22*d := by
    apply evalStep (i := 20*d) step (by clear * - hd; omega) h17 h15 h14 h9 <;> (clear * - hd; omega)
  have h13 : f (13*d) = 13*d := by
    apply evalStep (i := 13*d) step (by clear * - hd; omega) h10 h8 h6 h5 <;> (clear * - hd; omega)
  have h18 : f (18*d) = 13*d := by
    apply evalStep (i := 18*d) step (by clear * - hd; omega) h15 h13 h7 h5 <;> (clear * - hd; omega)
  have h23 : f (23*d) = 8*d := by
    apply evalStep (i := 23*d) step (by clear * - hd; omega) h20 h18 h1 h10 <;> (clear * - hd; omega)
  have h16 : f (16*d) = 10*d := by
    apply evalStep (i := 16*d) step (by clear * - hd; omega) h13 h11 h3 h10 <;> (clear * - hd; omega)
  have h21 : f (21*d) = 14*d := by
    apply evalStep (i := 21*d) step (by clear * - hd; omega) h18 h16 h8 h11 <;> (clear * - hd; omega)
  have h26 : f (26*d) = 25*d := by
    apply evalStep (i := 26*d) step (by clear * - hd; omega) h23 h21 h18 h12 <;> (clear * - hd; omega)
  have h19 : f (19*d) = 9*d := by
    apply evalStep (i := 19*d) step (by clear * - hd; omega) h16 h14 h9 h3 <;> (clear * - hd; omega)
  have h24 : f (24*d) = 18*d := by
    apply evalStep (i := 24*d) step (by clear * - hd; omega) h21 h19 h10 h15 <;> (clear * - hd; omega)
  have h29 : f (29*d) = 10*d := by
    apply evalStep (i := 29*d) step (by clear * - hd; omega) h26 h24 h4 h11 <;> (clear * - hd; omega)
  have h22 : f (22*d) = 23*d := by
    apply evalStep (i := 22*d) step (by clear * - hd; omega) h19 h17 h13 h16 <;> (clear * - hd; omega)
  have h27 : f (27*d) = 10*d := by
    apply evalStep (i := 27*d) step (by clear * - hd; omega) h24 h22 h9 h4 <;> (clear * - hd; omega)
  have h32 : f (32*d) = 46*d := by
    apply evalStep (i := 32*d) step (by clear * - hd; omega) h29 h27 h22 h22 <;> (clear * - hd; omega)
  have safety := (rec (35*d) (by clear * - hd; omega)).1
  rw [show 35*d-3*d = 32*d by omega,h32] at safety
  clear * - safety hd
  omega

theorem mortality_left_of_seven_fourths (n k : ℕ) (hk : 0 < k) (lo : 3*k ≤ 2*n) (hi : 4*n < 7*k) :
    ¬ Immortal n k := by
  rcases eq_or_lt_of_le lo with eq | down
  · have a : n=3*(k/2) := by omega
    have b : k=2*(k/2) := by omega
    simpa only [←a,←b] using threeHalves (k/2) (by omega)
  by_cases l : 7*n < 11*k
  · exact cell1 n k hk down l
  by_cases r : 3*n < 5*k
  · exact cell2 n k hk (by omega) r
  by_cases e : 3*n = 5*k
  · have a : n=5*(k/3) := by omega
    have b : k=3*(k/3) := by omega
    simpa only [←a,←b] using fiveThirds (k/3) (by omega)
  exact cell3 n k hk (by omega) hi

end HofstadterMiddle

/-!
# Mortality on both sides of the Hofstadter ray n = 2k

For `7k ≤ 4n ≤ 9k` with `n ≠ 2k`, assume a surviving sequence and write
`n = 2k − d` or `2k + d`. Each line of the finite calculation below uses
four previously computed terms, corresponding to the two lags and the two
resulting lookup indices. Every index and value is a linear form in `k,d`.

Below the ray with `4d < k`, the recurrence forces `f(11k−3d)=13k−6d`,
which is at least `12k−3d`. At `k=4d` it forces `f(41d)=46d`.
Above the ray it forces `f(13k+5d)=16k+3d`, at least `14k+5d`.
These are upper bounds on the first failure index. A sequence can fail earlier.
-/

namespace HofstadterStrips

open OMA.S_oeis_a240821

private theorem evalStep {k n stop : ℕ} {f : ℕ → ℕ}
    (step : ∀ i, n < i → i < stop → f i = f (i-f (i-k)) + f (i-f (i-n)))
    {i a b x y A B X Y t : ℕ} (hni : n < i) (hst : i < stop)
    (ha : f a=A) (hb : f b=B) (hx : f x=X) (hy : f y=Y)
    (ia : i-k=a) (ib : i-n=b) (ix : i-A=x) (iy : i-B=y) (v : X+Y=t) : f i=t := by
  rw [step i hni hst,ia,ib,ha,hb,ix,iy,hx,hy,v]

set_option maxHeartbeats 4000000 in
theorem lower_obstruction (k d : ℕ) (hd : 0 < d) (hk : 4*d < k) (f : ℕ → ℕ)
    (init : ∀ i, 1 ≤ i → i ≤ 2*k-d → f i = i)
    (step : ∀ i, 2*k-d < i → i < 12*k-3*d → f i = f (i-f (i-k)) + f (i-f (i-(2*k-d)))) :
    f (11*k-3*d) = 13*k-6*d := by
  have h2_m3 : f (2*k-3*d) = 2*k-3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_m2 : f (k-2*d) = k-2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_0 : f (k) = k := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_m1 : f (2*k-d) = 2*k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m3 : f (3*k-3*d) = 3*k-d := by
    apply evalStep (i := 3*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m3 h1_m2 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h2_m2 : f (2*k-2*d) = 2*k-2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h4_m3 : f (4*k-3*d) = 3*k-3*d := by
    apply evalStep (i := 4*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m3 h2_m2 h1_m2 h2_m1 <;> (clear * - hd hk; omega)
  have h1_m1 : f (k-d) = k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m2 : f (3*k-2*d) = 3*k-d := by
    apply evalStep (i := 3*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m2 h1_m1 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h0_1 : f (d) = d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_0 : f (2*k) = 3*k-d := by
    apply evalStep (i := 2*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_0 h0_1 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m3 : f (5*k-3*d) = 5*k-3*d := by
    apply evalStep (i := 5*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m3 h3_m2 h2_0 h2_m2 <;> (clear * - hd hk; omega)
  have h4_m2 : f (4*k-2*d) = 3*k-2*d := by
    apply evalStep (i := 4*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m2 h2_m1 h1_m1 h2_m1 <;> (clear * - hd hk; omega)
  have h3_m1 : f (3*k-d) = 3*k-d := by
    apply evalStep (i := 3*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m1 h1_0 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h6_m3 : f (6*k-3*d) = 4*k-d := by
    apply evalStep (i := 6*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m3 h4_m2 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h5_m2 : f (5*k-2*d) = 5*k-2*d := by
    apply evalStep (i := 5*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m2 h3_m1 h2_0 h2_m1 <;> (clear * - hd hk; omega)
  have h7_m3 : f (7*k-3*d) = 5*k-2*d := by
    apply evalStep (i := 7*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m3 h5_m2 h3_m2 h2_m1 <;> (clear * - hd hk; omega)
  have h4_m1 : f (4*k-d) = 2*k := by
    apply evalStep (i := 4*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m1 h2_0 h1_0 h1_0 <;> (clear * - hd hk; omega)
  have h6_m2 : f (6*k-2*d) = 4*k-2*d := by
    apply evalStep (i := 6*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m2 h4_m1 h1_0 h4_m2 <;> (clear * - hd hk; omega)
  have h8_m3 : f (8*k-3*d) = 5*k-d := by
    apply evalStep (i := 8*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m3 h6_m2 h3_m1 h4_m1 <;> (clear * - hd hk; omega)
  have h1_1 : f (k+d) = k+d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_0 : f (3*k) = 2*k := by
    apply evalStep (i := 3*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_0 h1_1 h0_1 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m1 : f (5*k-d) = 6*k-2*d := by
    apply evalStep (i := 5*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m1 h3_0 h3_m1 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m2 : f (7*k-2*d) = 3*k := by
    apply evalStep (i := 7*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m2 h5_m1 h3_0 h1_0 <;> (clear * - hd hk; omega)
  have h9_m3 : f (9*k-3*d) = 7*k-3*d := by
    apply evalStep (i := 9*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_m3 h7_m2 h4_m2 h6_m3 <;> (clear * - hd hk; omega)
  have h0_2 : f (2*d) = 2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_1 : f (2*k+d) = 3*k-d := by
    apply evalStep (i := 2*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_1 h0_2 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h4_0 : f (4*k) = 4*k := by
    apply evalStep (i := 4*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_0 h2_1 h2_0 h1_1 <;> (clear * - hd hk; omega)
  have h6_m1 : f (6*k-d) = 2*k := by
    apply evalStep (i := 6*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m1 h4_0 h0_1 h2_m1 <;> (clear * - hd hk; omega)
  have h8_m2 : f (8*k-2*d) = 9*k-4*d := by
    apply evalStep (i := 8*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m2 h6_m1 h5_m2 h6_m2 <;> (clear * - hd hk; omega)
  have h10_m3 : f (10*k-3*d) = 3*k+d := by
    apply evalStep (i := 10*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_m3 h8_m2 h3_0 h1_1 <;> (clear * - hd hk; omega)
  have h1_2 : f (k+2*d) = k+2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_1 : f (3*k+d) = 2*k+d := by
    apply evalStep (i := 3*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_1 h1_2 h0_2 h2_m1 <;> (clear * - hd hk; omega)
  have h5_0 : f (5*k) = 4*k-d := by
    apply evalStep (i := 5*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_0 h3_1 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m1 : f (7*k-d) = 8*k-2*d := by
    apply evalStep (i := 7*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m1 h5_0 h5_m1 h3_0 <;> (clear * - hd hk; omega)
  have h9_m2 : f (9*k-2*d) = k+2*d := by
    apply evalStep (i := 9*k-2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_m2 h7_m1 h0_2 h1_0 <;> (clear * - hd hk; omega)
  have h2_m4 : f (2*k-4*d) = 2*k-4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_m3 : f (k-3*d) = k-3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m4 : f (3*k-4*d) = 3*k-d := by
    apply evalStep (i := 3*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m4 h1_m3 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h4_m4 : f (4*k-4*d) = 3*k-4*d := by
    apply evalStep (i := 4*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m4 h2_m3 h1_m3 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m4 : f (5*k-4*d) = 5*k-4*d := by
    apply evalStep (i := 5*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m4 h3_m3 h2_0 h2_m3 <;> (clear * - hd hk; omega)
  have h6_m4 : f (6*k-4*d) = 4*k-d := by
    apply evalStep (i := 6*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m4 h4_m3 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m4 : f (7*k-4*d) = 5*k-2*d := by
    apply evalStep (i := 7*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m4 h5_m3 h3_m3 h2_m1 <;> (clear * - hd hk; omega)
  have h8_m4 : f (8*k-4*d) = 6*k-4*d := by
    apply evalStep (i := 8*k-4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m4 h6_m3 h3_m2 h4_m3 <;> (clear * - hd hk; omega)
  have h2_m5 : f (2*k-5*d) = 2*k-5*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_m4 : f (k-4*d) = k-4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m5 : f (3*k-5*d) = 3*k-d := by
    apply evalStep (i := 3*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m5 h1_m4 h1_0 h2_m1 <;> (clear * - hd hk; omega)
  have h4_m5 : f (4*k-5*d) = 3*k-5*d := by
    apply evalStep (i := 4*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_m5 h2_m4 h1_m4 h2_m1 <;> (clear * - hd hk; omega)
  have h5_m5 : f (5*k-5*d) = 5*k-5*d := by
    apply evalStep (i := 5*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_m5 h3_m4 h2_0 h2_m4 <;> (clear * - hd hk; omega)
  have h6_m5 : f (6*k-5*d) = 4*k-d := by
    apply evalStep (i := 6*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_m5 h4_m4 h1_0 h3_m1 <;> (clear * - hd hk; omega)
  have h7_m5 : f (7*k-5*d) = 5*k-2*d := by
    apply evalStep (i := 7*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_m5 h5_m4 h3_m4 h2_m1 <;> (clear * - hd hk; omega)
  have h8_m5 : f (8*k-5*d) = 6*k-5*d := by
    apply evalStep (i := 8*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_m5 h6_m4 h3_m3 h4_m4 <;> (clear * - hd hk; omega)
  have h9_m5 : f (9*k-5*d) = 5*k-3*d := by
    apply evalStep (i := 9*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_m5 h7_m4 h3_0 h4_m3 <;> (clear * - hd hk; omega)
  have h10_m5 : f (10*k-5*d) = 7*k-2*d := by
    apply evalStep (i := 10*k-5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_m5 h8_m4 h5_m2 h4_m1 <;> (clear * - hd hk; omega)
  have h11_m3 : f (11*k-3*d) = 13*k-6*d := by
    apply evalStep (i := 11*k-3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h10_m3 h9_m2 h8_m4 h10_m5 <;> (clear * - hd hk; omega)
  exact h11_m3

theorem lower_mortal (k d : ℕ) (hd : 0 < d) (hk : 4*d < k) : ¬ Immortal (2*k-d) k := by
  rintro ⟨f, init, rec⟩
  have bad := lower_obstruction k d hd hk f init (fun i hi _ => (rec i hi).2.2)
  have safety := (rec (12*k-3*d) (by omega)).1
  rw [show 12*k-3*d-k = 11*k-3*d by omega,bad] at safety
  omega

set_option maxHeartbeats 4000000 in
theorem upper_obstruction (k d : ℕ) (hd : 0 < d) (hk : 4*d ≤ k) (f : ℕ → ℕ)
    (init : ∀ i, 1 ≤ i → i ≤ 2*k+d → f i = i)
    (step : ∀ i, 2*k+d < i → i < 14*k+5*d → f i = f (i-f (i-k)) + f (i-f (i-(2*k+d)))) :
    f (13*k+5*d) = 16*k+3*d := by
  have h1_5 : f (k+5*d) = k+5*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h0_4 : f (4*d) = 4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h1_0 : f (k) = k := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_1 : f (2*k+d) = 2*k+d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_5 : f (2*k+5*d) = 3*k+d := by
    apply evalStep (i := 2*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_5 h0_4 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h1_4 : f (k+4*d) = k+4*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_5 : f (3*k+5*d) = 2*k+5*d := by
    apply evalStep (i := 3*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_5 h1_4 h0_4 h2_1 <;> (clear * - hd hk; omega)
  have h0_3 : f (3*d) = 3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_4 : f (2*k+4*d) = 3*k+d := by
    apply evalStep (i := 2*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_4 h0_3 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h2_0 : f (2*k) = 2*k := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h4_5 : f (4*k+5*d) = 3*k+4*d := by
    apply evalStep (i := 4*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_5 h2_4 h2_0 h1_4 <;> (clear * - hd hk; omega)
  have h1_3 : f (k+3*d) = k+3*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_4 : f (3*k+4*d) = 2*k+4*d := by
    apply evalStep (i := 3*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_4 h1_3 h0_3 h2_1 <;> (clear * - hd hk; omega)
  have h3_1 : f (3*k+d) = 3*k+d := by
    apply evalStep (i := 3*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_1 h1_0 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h5_5 : f (5*k+5*d) = 5*k+2*d := by
    apply evalStep (i := 5*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_5 h3_4 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h0_2 : f (2*d) = 2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_3 : f (2*k+3*d) = 3*k+d := by
    apply evalStep (i := 2*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_3 h0_2 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h4_4 : f (4*k+4*d) = 3*k+3*d := by
    apply evalStep (i := 4*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_4 h2_3 h2_0 h1_3 <;> (clear * - hd hk; omega)
  have h1_2 : f (k+2*d) = k+2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h0_1 : f (d) = d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h2_2 : f (2*k+2*d) = 3*k+d := by
    apply evalStep (i := 2*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h1_2 h0_1 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h1_1 : f (k+d) = k+d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_2 : f (3*k+2*d) = 2*k+2*d := by
    apply evalStep (i := 3*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_2 h1_1 h0_1 h2_1 <;> (clear * - hd hk; omega)
  have h6_5 : f (6*k+5*d) = 3*k+5*d := by
    apply evalStep (i := 6*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_5 h4_4 h1_3 h3_2 <;> (clear * - hd hk; omega)
  have h3_3 : f (3*k+3*d) = 2*k+3*d := by
    apply evalStep (i := 3*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_3 h1_2 h0_2 h2_1 <;> (clear * - hd hk; omega)
  have h5_4 : f (5*k+4*d) = 5*k+2*d := by
    apply evalStep (i := 5*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_4 h3_3 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h1_m1 : f (k-d) = k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_0 : f (3*k) = 3*k+d := by
    apply evalStep (i := 3*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_0 h1_m1 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h2_m1 : f (2*k-d) = 2*k-d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h4_0 : f (4*k) = 3*k := by
    apply evalStep (i := 4*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_0 h2_m1 h1_m1 h2_1 <;> (clear * - hd hk; omega)
  have h7_5 : f (7*k+5*d) = 6*k+d := by
    apply evalStep (i := 7*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_5 h5_4 h4_0 h2_3 <;> (clear * - hd hk; omega)
  have h4_3 : f (4*k+3*d) = 3*k+2*d := by
    apply evalStep (i := 4*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_3 h2_2 h2_0 h1_2 <;> (clear * - hd hk; omega)
  have h6_4 : f (6*k+4*d) = 3*k+4*d := by
    apply evalStep (i := 6*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_4 h4_3 h1_2 h3_2 <;> (clear * - hd hk; omega)
  have h4_1 : f (4*k+d) = 3*k+d := by
    apply evalStep (i := 4*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_1 h2_0 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h5_1 : f (5*k+d) = 4*k := by
    apply evalStep (i := 5*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_1 h3_0 h2_0 h2_0 <;> (clear * - hd hk; omega)
  have h8_5 : f (8*k+5*d) = 7*k+d := by
    apply evalStep (i := 8*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_5 h6_4 h2_4 h5_1 <;> (clear * - hd hk; omega)
  have h5_3 : f (5*k+3*d) = 5*k+2*d := by
    apply evalStep (i := 5*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_3 h3_2 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h7_4 : f (7*k+4*d) = 6*k+d := by
    apply evalStep (i := 7*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_4 h5_3 h4_0 h2_2 <;> (clear * - hd hk; omega)
  have h9_5 : f (9*k+5*d) = 5*k+5*d := by
    apply evalStep (i := 9*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_5 h7_4 h2_4 h3_4 <;> (clear * - hd hk; omega)
  have h4_2 : f (4*k+2*d) = 4*k+d := by
    apply evalStep (i := 4*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h3_2 h2_1 h2_0 h2_1 <;> (clear * - hd hk; omega)
  have h6_3 : f (6*k+3*d) = 4*k+2*d := by
    apply evalStep (i := 6*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_3 h4_2 h1_1 h2_2 <;> (clear * - hd hk; omega)
  have h8_4 : f (8*k+4*d) = 7*k+2*d := by
    apply evalStep (i := 8*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_4 h6_3 h2_3 h4_2 <;> (clear * - hd hk; omega)
  have h1_m2 : f (k-2*d) = k-2*d := init _ (by clear * - hd hk; omega) (by clear * - hd hk; omega)
  have h3_m1 : f (3*k-d) = 3*k+d := by
    apply evalStep (i := 3*k-d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h2_m1 h1_m2 h1_0 h2_1 <;> (clear * - hd hk; omega)
  have h5_0 : f (5*k) = 4*k-d := by
    apply evalStep (i := 5*k) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_0 h3_m1 h2_0 h2_m1 <;> (clear * - hd hk; omega)
  have h10_5 : f (10*k+5*d) = 6*k+2*d := by
    apply evalStep (i := 10*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_5 h8_4 h5_0 h3_3 <;> (clear * - hd hk; omega)
  have h5_2 : f (5*k+2*d) = 3*k+2*d := by
    apply evalStep (i := 5*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h4_2 h3_1 h1_1 h2_1 <;> (clear * - hd hk; omega)
  have h7_3 : f (7*k+3*d) = 6*k+2*d := by
    apply evalStep (i := 7*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_3 h5_2 h3_1 h4_1 <;> (clear * - hd hk; omega)
  have h9_4 : f (9*k+4*d) = 5*k+3*d := by
    apply evalStep (i := 9*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_4 h7_3 h2_2 h3_2 <;> (clear * - hd hk; omega)
  have h6_2 : f (6*k+2*d) = 6*k+2*d := by
    apply evalStep (i := 6*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_2 h4_1 h3_0 h3_1 <;> (clear * - hd hk; omega)
  have h11_5 : f (11*k+5*d) = 11*k+4*d := by
    apply evalStep (i := 11*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h10_5 h9_4 h5_3 h6_2 <;> (clear * - hd hk; omega)
  have h8_3 : f (8*k+3*d) = 4*k+2*d := by
    apply evalStep (i := 8*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_3 h6_2 h2_1 h2_1 <;> (clear * - hd hk; omega)
  have h10_4 : f (10*k+4*d) = 10*k+2*d := by
    apply evalStep (i := 10*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h9_4 h8_3 h5_1 h6_2 <;> (clear * - hd hk; omega)
  have h12_5 : f (12*k+5*d) = 4*k+2*d := by
    apply evalStep (i := 12*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h11_5 h10_4 h1_1 h2_3 <;> (clear * - hd hk; omega)
  have h7_2 : f (7*k+2*d) = 3*k+2*d := by
    apply evalStep (i := 7*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_2 h5_1 h1_0 h3_2 <;> (clear * - hd hk; omega)
  have h6_1 : f (6*k+d) = 5*k+2*d := by
    apply evalStep (i := 6*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h5_1 h4_0 h2_1 h3_1 <;> (clear * - hd hk; omega)
  have h9_3 : f (9*k+3*d) = 9*k+2*d := by
    apply evalStep (i := 9*k+3*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_3 h7_2 h5_1 h6_1 <;> (clear * - hd hk; omega)
  have h11_4 : f (11*k+4*d) = 4*k+3*d := by
    apply evalStep (i := 11*k+4*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h10_4 h9_3 h1_2 h2_2 <;> (clear * - hd hk; omega)
  have h8_2 : f (8*k+2*d) = 7*k := by
    apply evalStep (i := 8*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h7_2 h6_1 h5_0 h3_0 <;> (clear * - hd hk; omega)
  have h7_1 : f (7*k+d) = 4*k+d := by
    apply evalStep (i := 7*k+d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h6_1 h5_0 h2_m1 h3_2 <;> (clear * - hd hk; omega)
  have h9_2 : f (9*k+2*d) = 7*k+d := by
    apply evalStep (i := 9*k+2*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h8_2 h7_1 h2_2 h5_1 <;> (clear * - hd hk; omega)
  have h13_5 : f (13*k+5*d) = 16*k+3*d := by
    apply evalStep (i := 13*k+5*d) step (by clear * - hd hk; omega) (by clear * - hd hk; omega) h12_5 h11_4 h9_3 h9_2 <;> (clear * - hd hk; omega)
  exact h13_5

theorem upper_mortal (k d : ℕ) (hd : 0 < d) (hk : 4*d ≤ k) : ¬ Immortal (2*k+d) k := by
  rintro ⟨f, init, rec⟩
  have bad := upper_obstruction k d hd hk f init (fun i hi _ => (rec i hi).2.2)
  have safety := (rec (14*k+5*d) (by omega)).1
  rw [show 14*k+5*d-k = 13*k+5*d by omega,bad] at safety
  omega


set_option maxHeartbeats 4000000 in
theorem lower_boundary_obstruction (d : ℕ) (hd : 0 < d) (f : ℕ → ℕ)
    (init : ∀ i, 1 ≤ i → i ≤ 7*d → f i=i)
    (step : ∀ i, 7*d < i → i < 45*d → f i = f (i-f (i-4*d)) + f (i-f (i-7*d))) :
    f (41*d) = 46*d := by
  have h5 : f (5*d) = 5*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h2 : f (2*d) = 2*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h4 : f (4*d) = 4*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h7 : f (7*d) = 7*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h9 : f (9*d) = 11*d := by
    apply evalStep (i := 9*d) step (by clear * - hd; omega) (by clear * - hd; omega) h5 h2 h4 h7 <;> (clear * - hd; omega)
  have h6 : f (6*d) = 6*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h13 : f (13*d) = 9*d := by
    apply evalStep (i := 13*d) step (by clear * - hd; omega) (by clear * - hd; omega) h9 h6 h2 h7 <;> (clear * - hd; omega)
  have h3 : f (3*d) = 3*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h10 : f (10*d) = 11*d := by
    apply evalStep (i := 10*d) step (by clear * - hd; omega) (by clear * - hd; omega) h6 h3 h4 h7 <;> (clear * - hd; omega)
  have h1 : f (1*d) = 1*d := init _ (by clear * - hd; omega) (by clear * - hd; omega)
  have h8 : f (8*d) = 11*d := by
    apply evalStep (i := 8*d) step (by clear * - hd; omega) (by clear * - hd; omega) h4 h1 h4 h7 <;> (clear * - hd; omega)
  have h17 : f (17*d) = 17*d := by
    apply evalStep (i := 17*d) step (by clear * - hd; omega) (by clear * - hd; omega) h13 h10 h8 h6 <;> (clear * - hd; omega)
  have h14 : f (14*d) = 10*d := by
    apply evalStep (i := 14*d) step (by clear * - hd; omega) (by clear * - hd; omega) h10 h7 h3 h7 <;> (clear * - hd; omega)
  have h11 : f (11*d) = 11*d := by
    apply evalStep (i := 11*d) step (by clear * - hd; omega) (by clear * - hd; omega) h7 h4 h4 h7 <;> (clear * - hd; omega)
  have h21 : f (21*d) = 15*d := by
    apply evalStep (i := 21*d) step (by clear * - hd; omega) (by clear * - hd; omega) h17 h14 h4 h11 <;> (clear * - hd; omega)
  have h18 : f (18*d) = 18*d := by
    apply evalStep (i := 18*d) step (by clear * - hd; omega) (by clear * - hd; omega) h14 h11 h8 h7 <;> (clear * - hd; omega)
  have h25 : f (25*d) = 18*d := by
    apply evalStep (i := 25*d) step (by clear * - hd; omega) (by clear * - hd; omega) h21 h18 h10 h7 <;> (clear * - hd; omega)
  have h15 : f (15*d) = 8*d := by
    apply evalStep (i := 15*d) step (by clear * - hd; omega) (by clear * - hd; omega) h11 h8 h4 h4 <;> (clear * - hd; omega)
  have h22 : f (22*d) = 14*d := by
    apply evalStep (i := 22*d) step (by clear * - hd; omega) (by clear * - hd; omega) h18 h15 h4 h14 <;> (clear * - hd; omega)
  have h29 : f (29*d) = 19*d := by
    apply evalStep (i := 29*d) step (by clear * - hd; omega) (by clear * - hd; omega) h25 h22 h11 h15 <;> (clear * - hd; omega)
  have h12 : f (12*d) = 8*d := by
    apply evalStep (i := 12*d) step (by clear * - hd; omega) (by clear * - hd; omega) h8 h5 h1 h7 <;> (clear * - hd; omega)
  have h19 : f (19*d) = 22*d := by
    apply evalStep (i := 19*d) step (by clear * - hd; omega) (by clear * - hd; omega) h15 h12 h11 h11 <;> (clear * - hd; omega)
  have h26 : f (26*d) = 12*d := by
    apply evalStep (i := 26*d) step (by clear * - hd; omega) (by clear * - hd; omega) h22 h19 h12 h4 <;> (clear * - hd; omega)
  have h33 : f (33*d) = 25*d := by
    apply evalStep (i := 33*d) step (by clear * - hd; omega) (by clear * - hd; omega) h29 h26 h14 h21 <;> (clear * - hd; omega)
  have h16 : f (16*d) = 16*d := by
    apply evalStep (i := 16*d) step (by clear * - hd; omega) (by clear * - hd; omega) h12 h9 h8 h5 <;> (clear * - hd; omega)
  have h23 : f (23*d) = 8*d := by
    apply evalStep (i := 23*d) step (by clear * - hd; omega) (by clear * - hd; omega) h19 h16 h1 h7 <;> (clear * - hd; omega)
  have h30 : f (30*d) = 32*d := by
    apply evalStep (i := 30*d) step (by clear * - hd; omega) (by clear * - hd; omega) h26 h23 h18 h22 <;> (clear * - hd; omega)
  have h37 : f (37*d) = 13*d := by
    apply evalStep (i := 37*d) step (by clear * - hd; omega) (by clear * - hd; omega) h33 h30 h12 h5 <;> (clear * - hd; omega)
  have h20 : f (20*d) = 15*d := by
    apply evalStep (i := 20*d) step (by clear * - hd; omega) (by clear * - hd; omega) h16 h13 h4 h11 <;> (clear * - hd; omega)
  have h27 : f (27*d) = 30*d := by
    apply evalStep (i := 27*d) step (by clear * - hd; omega) (by clear * - hd; omega) h23 h20 h19 h12 <;> (clear * - hd; omega)
  have h34 : f (34*d) = 6*d := by
    apply evalStep (i := 34*d) step (by clear * - hd; omega) (by clear * - hd; omega) h30 h27 h2 h4 <;> (clear * - hd; omega)
  have h24 : f (24*d) = 18*d := by
    apply evalStep (i := 24*d) step (by clear * - hd; omega) (by clear * - hd; omega) h20 h17 h9 h7 <;> (clear * - hd; omega)
  have h28 : f (28*d) = 20*d := by
    apply evalStep (i := 28*d) step (by clear * - hd; omega) (by clear * - hd; omega) h24 h21 h10 h13 <;> (clear * - hd; omega)
  have h31 : f (31*d) = 10*d := by
    apply evalStep (i := 31*d) step (by clear * - hd; omega) (by clear * - hd; omega) h27 h24 h1 h13 <;> (clear * - hd; omega)
  have h35 : f (35*d) = 26*d := by
    apply evalStep (i := 35*d) step (by clear * - hd; omega) (by clear * - hd; omega) h31 h28 h25 h15 <;> (clear * - hd; omega)
  have h41 : f (41*d) = 46*d := by
    apply evalStep (i := 41*d) step (by clear * - hd; omega) (by clear * - hd; omega) h37 h34 h28 h35 <;> (clear * - hd; omega)
  exact h41

theorem lower_boundary_mortal (d : ℕ) (hd : 0 < d) : ¬ Immortal (7*d) (4*d) := by
  rintro ⟨f, init, rec⟩
  have bad := lower_boundary_obstruction d hd f init (fun i hi _ => (rec i hi).2.2)
  have safety := (rec (45*d) (by omega)).1
  rw [show 45*d-4*d = 41*d by omega,bad] at safety
  omega

theorem mortality_near_two (n k : ℕ) (hk : 0 < k) (lo : 7*k ≤ 4*n) (hi : 4*n ≤ 9*k)
    (off : n ≠ 2*k) : ¬ Immortal n k := by
  rcases lt_or_gt_of_ne off with below | above
  · let d := 2*k-n
    have hd : 0 < d := by dsimp [d]; omega
    have hn : n = 2*k-d := by dsimp [d]; omega
    have kl : 4*d ≤ k := by dsimp [d]; omega
    obtain eq | lt := eq_or_lt_of_le kl
    · have e : n = 7*d := by omega
      rw [e, ← eq]
      exact lower_boundary_mortal d hd
    · rw [hn]
      exact lower_mortal k d hd lt
  · let d := n-2*k
    have hd : 0 < d := by dsimp [d]; omega
    have hn : n = 2*k+d := by dsimp [d]; omega
    have kl : 4*d ≤ k := by dsimp [d]; omega
    rw [hn]
    exact upper_mortal k d hd kl


end HofstadterStrips
theorem OMA.solution : OMA.R_oeis_a240821_R3.H1 := by
  intro n k hk lo hi off
  by_cases edge : 4*n < 7*k
  · exact HofstadterMiddle.mortality_left_of_seven_fourths n k hk lo edge
  · exact HofstadterStrips.mortality_near_two n k hk (by omega) hi off
