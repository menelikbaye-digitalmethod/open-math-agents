import OMAReductions.R_mo_429329_R1

/-!
# Well-definedness of the Lawrence-Krammer-Bigelow representation modulo every prime p

We construct the explicit two-sided inverse `generatorMatrixInv p g` of `generatorMatrix p g`
over `Laurent p = AddMonoidAlgebra (ZMod p) (ℤ × ℤ)`, verify both the distant commutation
relations (`i + 2 ≤ j`) and the adjacent Artin braid relations (`i + 1 = j`) on basis vectors,
and lift to a group homomorphism `BraidGroup n →* (Matrices n p)ˣ` via `PresentedGroup.toGroup`.

Credit: @IvanWest33
-/

namespace OMA.MO429329LKB

open OMA.S_mo_429329
open scoped Matrix
noncomputable section

private abbrev qL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (1, 0) 1
private abbrev qiL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (-1, 0) 1
private abbrev tL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (0, 1) 1
private abbrev tiL (p : ℕ) : Laurent p := AddMonoidAlgebra.single (0, -1) 1

private lemma qL_mul_qiL (p : ℕ) : qL p * qiL p = 1 := by
  simp [qL, qiL, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  rfl

private lemma qiL_mul_qL (p : ℕ) : qiL p * qL p = 1 := by
  rw [mul_comm, qL_mul_qiL]

private lemma tL_mul_tiL (p : ℕ) : tL p * tiL p = 1 := by
  simp [tL, tiL, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  rfl

private lemma tiL_mul_tL (p : ℕ) : tiL p * tL p = 1 := by
  rw [mul_comm, tL_mul_tiL]

/-- Basis vector `e_{a, b}` in `PairIndex n → Laurent p`. -/
private def eVec {n : ℕ} (p a b : ℕ) : PairIndex n → Laurent p :=
  basisEntry p a b

private lemma eVec_eq_single {n : ℕ} (p : ℕ) (s : PairIndex n) :
    eVec (n := n) p s.val.1.val s.val.2.val = fun r => if r = s then 1 else 0 := by
  funext r
  unfold eVec basisEntry
  by_cases hrs : r = s
  · subst hrs; simp
  · have hne : ¬ (r.val.1.val = s.val.1.val ∧ r.val.2.val = s.val.2.val) := by
      rintro ⟨h1, h2⟩
      apply hrs
      apply Subtype.ext
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    simp [hrs, hne]

private lemma mulVec_eVec {n : ℕ} (p : ℕ) (M : Matrices n p) (s : PairIndex n) :
    M *ᵥ eVec p s.val.1.val s.val.2.val = fun r => M r s := by
  rw [eVec_eq_single]
  funext r
  simp [Matrix.mulVec, dotProduct]

private lemma mulVec_eVec_nat {n : ℕ} (p : ℕ) (M : Matrices n p) {a b : ℕ}
    (hab : a < b) (hb : b < n) :
    M *ᵥ eVec p a b = fun r => M r ⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab⟩ :=
  mulVec_eVec p M ⟨(⟨a, hab.trans hb⟩, ⟨b, hb⟩), hab⟩

private lemma matrix_eq_of_mulVec_eVec {n : ℕ} {p : ℕ} {A B : Matrices n p}
    (h : ∀ s : PairIndex n, A *ᵥ eVec p s.val.1.val s.val.2.val = B *ᵥ eVec p s.val.1.val s.val.2.val) :
    A = B := by
  funext r s
  have hs := congr_fun (h s) r
  simpa [mulVec_eVec] using hs

private lemma one_mulVec_eVec {n : ℕ} (p : ℕ) {a b : ℕ} (_hab : a < b) (_hb : b < n) :
    (1 : Matrices n p) *ᵥ eVec p a b = eVec p a b := by
  rw [Matrix.one_mulVec]

/-- Explicit inverse of `generatorMatrix p g`. -/
private def generatorMatrixInv {n : ℕ} (p : ℕ) (g : Generator n) : Matrices n p :=
  fun r s =>
    let i := g.val
    let j := s.val.1.val
    let k := s.val.2.val
    let qi : Laurent p := qiL p
    let ti : Laurent p := tiL p
    let e := fun a b => basisEntry p a b r
    if i + 1 = j then
      e i k
    else if i = j ∧ i + 1 = k then
      -(ti * qi ^ 2) * e j k
    else if i = j then
      qi * e (j + 1) k + (1 - qi) * e j k + (qi - qi ^ 2) * ti * e i (i + 1)
    else if i + 1 = k then
      e j i
    else if i = k then
      qi * e j (k + 1) + (1 - qi) * e j k - (qi - qi ^ 2) * e i (i + 1)
    else
      e j k

-- Action of `generatorMatrix p g` on basis vectors `eVec p j k` (with `j < k < n`).
private lemma gen_eVec_c1 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val + 1 = j) :
    generatorMatrix p g *ᵥ eVec p j k =
      qL p • eVec p g.val k + (qL p ^ 2 - qL p) • eVec p g.val j + (1 - qL p) • eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrix, eVec, qL]

private lemma gen_eVec_c2 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = j) (h2 : g.val + 1 = k) :
    generatorMatrix p g *ᵥ eVec p j k = -(tL p * qL p ^ 2) • eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1; subst h2
  simp [generatorMatrix, eVec, qL, tL]

private lemma gen_eVec_c3 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = j) (h2 : g.val + 1 ≠ k) :
    generatorMatrix p g *ᵥ eVec p j k = eVec p (j + 1) k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrix, eVec, h2]

private lemma gen_eVec_c4 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val + 1 = k) (h2 : g.val ≠ j) :
    generatorMatrix p g *ᵥ eVec p j k =
      qL p • eVec p j g.val + (1 - qL p) • eVec p j k - ((qL p ^ 2 - qL p) * tL p) • eVec p g.val k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne : g.val + 1 ≠ j := by omega
  simp [generatorMatrix, eVec, qL, tL, hne, h2, mul_assoc]

private lemma gen_eVec_c5 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = k) :
    generatorMatrix p g *ᵥ eVec p j k = eVec p j (k + 1) := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne1 : g.val + 1 ≠ j := by omega
  have hne2 : g.val ≠ j := by omega
  simp [generatorMatrix, eVec, hne1, hne2]

private lemma gen_eVec_c6 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n)
    (h1 : g.val + 1 ≠ j) (h2 : g.val ≠ j) (h3 : g.val + 1 ≠ k) (h4 : g.val ≠ k) :
    generatorMatrix p g *ᵥ eVec p j k = eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  simp [generatorMatrix, eVec, h1, h2, h3, h4]

-- Action of `generatorMatrixInv p g` on basis vectors `eVec p j k`.
private lemma inv_eVec_c1 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val + 1 = j) :
    generatorMatrixInv p g *ᵥ eVec p j k = eVec p g.val k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrixInv, eVec]

private lemma inv_eVec_c2 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = j) (h2 : g.val + 1 = k) :
    generatorMatrixInv p g *ᵥ eVec p j k = -(tiL p * qiL p ^ 2) • eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1; subst h2
  simp [generatorMatrixInv, eVec, qiL, tiL]

private lemma inv_eVec_c3 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = j) (h2 : g.val + 1 ≠ k) :
    generatorMatrixInv p g *ᵥ eVec p j k =
      qiL p • eVec p (j + 1) k + (1 - qiL p) • eVec p j k +
        ((qiL p - qiL p ^ 2) * tiL p) • eVec p g.val (g.val + 1) := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  simp [generatorMatrixInv, eVec, qiL, tiL, h2, mul_assoc]

private lemma inv_eVec_c4 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val + 1 = k) (h2 : g.val ≠ j) :
    generatorMatrixInv p g *ᵥ eVec p j k = eVec p j g.val := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne : g.val + 1 ≠ j := by omega
  simp [generatorMatrixInv, eVec, hne, h2]

private lemma inv_eVec_c5 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n) (h1 : g.val = k) :
    generatorMatrixInv p g *ᵥ eVec p j k =
      qiL p • eVec p j (k + 1) + (1 - qiL p) • eVec p j k -
        (qiL p - qiL p ^ 2) • eVec p g.val (g.val + 1) := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  subst h1
  have hne1 : g.val + 1 ≠ j := by omega
  have hne2 : g.val ≠ j := by omega
  simp [generatorMatrixInv, eVec, qiL, hne1, hne2]

private lemma inv_eVec_c6 {n : ℕ} (p : ℕ) (g : Generator n) {j k : ℕ}
    (hjk : j < k) (hk : k < n)
    (h1 : g.val + 1 ≠ j) (h2 : g.val ≠ j) (h3 : g.val + 1 ≠ k) (h4 : g.val ≠ k) :
    generatorMatrixInv p g *ᵥ eVec p j k = eVec p j k := by
  rw [mulVec_eVec_nat p _ hjk hk]
  funext r
  simp [generatorMatrixInv, eVec, h1, h2, h3, h4]

private lemma laurent_cancel_1 (p : ℕ) : -(tL p * qL p ^ 2) * -(tiL p * qiL p ^ 2) = 1 := by
  have hq := qL_mul_qiL p
  have ht := tL_mul_tiL p
  calc
    -(tL p * qL p ^ 2) * -(tiL p * qiL p ^ 2)
      = (tL p * tiL p) * (qL p * qiL p) ^ 2 := by ring
    _ = 1 := by rw [ht, hq]; ring

private lemma gen_mul_inv {n : ℕ} (p : ℕ) (g : Generator n) :
    generatorMatrix p g * generatorMatrixInv p g = 1 := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have hg : g.val + 1 < n := by have := g.isLt; omega
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set i := g.val
  set j := s.val.1.val
  set k := s.val.2.val
  have hq := qL_mul_qiL p
  have ht := tL_mul_tiL p
  by_cases h1 : i + 1 = j
  · rw [inv_eVec_c1 p g hjk hk h1, gen_eVec_c3 p g (by omega) hk rfl (by omega), h1]
  · by_cases h2 : i = j ∧ i + 1 = k
    · rw [inv_eVec_c2 p g hjk hk h2.1 h2.2, Matrix.mulVec_smul,
        gen_eVec_c2 p g hjk hk h2.1 h2.2, smul_smul, mul_comm, laurent_cancel_1, one_smul]
    · by_cases h3 : i = j
      · have h3' : i + 1 ≠ k := fun h => h2 ⟨h3, h⟩
        rw [inv_eVec_c3 p g hjk hk h3 h3', Matrix.mulVec_add, Matrix.mulVec_add,
          Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c1 p g (by omega) hk (by omega),
          gen_eVec_c3 p g hjk hk h3 h3',
          gen_eVec_c2 p g (by omega) hg rfl rfl]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h3]
        have hc1 : qiL p * qL p = 1 := qiL_mul_qL p
        have hc2 : qiL p * (1 - qL p) + (1 - qiL p) = 0 := by
          calc qiL p * (1 - qL p) + (1 - qiL p) = 1 - qiL p * qL p := by ring
            _ = 0 := by rw [hc1]; ring
        have hc3 : qiL p * (qL p ^ 2 - qL p) + (qiL p - qiL p ^ 2) * tiL p * -(tL p * qL p ^ 2) = 0 := by
          calc qiL p * (qL p ^ 2 - qL p) + (qiL p - qiL p ^ 2) * tiL p * -(tL p * qL p ^ 2)
              = (qiL p * qL p) * qL p - (qiL p * qL p) - (tL p * tiL p) * ((qiL p * qL p) * qL p - (qiL p * qL p) ^ 2) := by ring
            _ = 0 := by rw [hc1, ht]; ring
        calc qiL p * (qL p * eVec p i k r + (qL p ^ 2 - qL p) * eVec p i (i + 1) r +
                (1 - qL p) * eVec p (i + 1) k r) +
              (1 - qiL p) * eVec p (i + 1) k r +
              (qiL p - qiL p ^ 2) * tiL p * (-(tL p * qL p ^ 2) * eVec p i (i + 1) r)
            = (qiL p * qL p) * eVec p i k r +
              (qiL p * (1 - qL p) + (1 - qiL p)) * eVec p (i + 1) k r +
              (qiL p * (qL p ^ 2 - qL p) + (qiL p - qiL p ^ 2) * tiL p * -(tL p * qL p ^ 2)) *
                eVec p i (i + 1) r := by ring
          _ = eVec p i k r := by rw [hc1, hc2, hc3]; ring
      · by_cases h4 : i + 1 = k
        · rw [inv_eVec_c4 p g hjk hk h4 h3, gen_eVec_c5 p g (by omega) (by omega) rfl]
          change eVec p j (i + 1) = eVec p j k
          rw [h4]
        · by_cases h5 : i = k
          · rw [inv_eVec_c5 p g hjk hk h5, Matrix.mulVec_sub, Matrix.mulVec_add,
              Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
              gen_eVec_c4 p g (by omega) (by omega) (by omega) h3,
              gen_eVec_c5 p g hjk hk h5,
              gen_eVec_c2 p g (by omega) hg rfl rfl]
            funext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h5]
            have hc1 : qiL p * qL p = 1 := qiL_mul_qL p
            have hc2 : qiL p * (1 - qL p) + (1 - qiL p) = 0 := by
              calc qiL p * (1 - qL p) + (1 - qiL p) = 1 - qiL p * qL p := by ring
                _ = 0 := by rw [hc1]; ring
            have hc3 : -(qiL p * ((qL p ^ 2 - qL p) * tL p)) - (qiL p - qiL p ^ 2) * -(tL p * qL p ^ 2) = 0 := by
              calc -(qiL p * ((qL p ^ 2 - qL p) * tL p)) - (qiL p - qiL p ^ 2) * -(tL p * qL p ^ 2)
                  = tL p * (-(qiL p * qL p) * qL p + (qiL p * qL p) + (qiL p * qL p) * qL p - (qiL p * qL p) ^ 2) := by ring
                _ = 0 := by rw [hc1]; ring
            calc qiL p * (qL p * eVec p j i r + (1 - qL p) * eVec p j (i + 1) r -
                    (qL p ^ 2 - qL p) * tL p * eVec p i (i + 1) r) +
                  (1 - qiL p) * eVec p j (i + 1) r -
                  (qiL p - qiL p ^ 2) * (-(tL p * qL p ^ 2) * eVec p i (i + 1) r)
                = (qiL p * qL p) * eVec p j i r +
                  (qiL p * (1 - qL p) + (1 - qiL p)) * eVec p j (i + 1) r +
                  (-(qiL p * ((qL p ^ 2 - qL p) * tL p)) - (qiL p - qiL p ^ 2) * -(tL p * qL p ^ 2)) *
                    eVec p i (i + 1) r := by ring
              _ = eVec p j i r := by rw [hc1, hc2, hc3]; ring
          · rw [inv_eVec_c6 p g hjk hk h1 h3 h4 h5, gen_eVec_c6 p g hjk hk h1 h3 h4 h5]

private lemma inv_mul_gen {n : ℕ} (p : ℕ) (g : Generator n) :
    generatorMatrixInv p g * generatorMatrix p g = 1 := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have hg : g.val + 1 < n := by have := g.isLt; omega
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  set i := g.val
  set j := s.val.1.val
  set k := s.val.2.val
  have hq := qL_mul_qiL p
  have ht := tL_mul_tiL p
  by_cases h1 : i + 1 = j
  · rw [gen_eVec_c1 p g hjk hk h1, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      inv_eVec_c3 p g (by omega) hk rfl (by omega),
      inv_eVec_c2 p g (by omega) (by omega) rfl h1,
      inv_eVec_c1 p g hjk hk h1]
    funext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h1]
    have hc2 : qL p * (1 - qiL p) + (1 - qL p) = 0 := by
      calc qL p * (1 - qiL p) + (1 - qL p) = 1 - qL p * qiL p := by ring
        _ = 0 := by rw [hq]; ring
    have hc3 : qL p * ((qiL p - qiL p ^ 2) * tiL p) + (qL p ^ 2 - qL p) * -(tiL p * qiL p ^ 2) = 0 := by
      calc qL p * ((qiL p - qiL p ^ 2) * tiL p) + (qL p ^ 2 - qL p) * -(tiL p * qiL p ^ 2)
          = tiL p * ((qL p * qiL p) - (qL p * qiL p) * qiL p - (qL p * qiL p) ^ 2 + (qL p * qiL p) * qiL p) := by ring
        _ = 0 := by rw [hq]; ring
    calc qL p * (qiL p * eVec p (i + 1) k r + (1 - qiL p) * eVec p i k r +
            (qiL p - qiL p ^ 2) * tiL p * eVec p i (i + 1) r) +
          (qL p ^ 2 - qL p) * (-(tiL p * qiL p ^ 2) * eVec p i (i + 1) r) +
          (1 - qL p) * eVec p i k r
        = (qL p * qiL p) * eVec p (i + 1) k r +
          (qL p * (1 - qiL p) + (1 - qL p)) * eVec p i k r +
          (qL p * ((qiL p - qiL p ^ 2) * tiL p) + (qL p ^ 2 - qL p) * -(tiL p * qiL p ^ 2)) *
            eVec p i (i + 1) r := by ring
      _ = eVec p (i + 1) k r := by rw [hq, hc2, hc3]; ring
  · by_cases h2 : i = j ∧ i + 1 = k
    · rw [gen_eVec_c2 p g hjk hk h2.1 h2.2, Matrix.mulVec_smul,
        inv_eVec_c2 p g hjk hk h2.1 h2.2, smul_smul, laurent_cancel_1, one_smul]
    · by_cases h3 : i = j
      · have h3' : i + 1 ≠ k := fun h => h2 ⟨h3, h⟩
        rw [gen_eVec_c3 p g hjk hk h3 h3', inv_eVec_c1 p g (by omega) hk (by omega)]
        change eVec p i k = eVec p j k
        rw [h3]
      · by_cases h4 : i + 1 = k
        · rw [gen_eVec_c4 p g hjk hk h4 h3, Matrix.mulVec_sub, Matrix.mulVec_add,
            Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            inv_eVec_c5 p g (by omega) (by omega) rfl,
            inv_eVec_c4 p g hjk hk h4 h3,
            inv_eVec_c2 p g (by omega) hk rfl h4]
          funext r
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h4]
          have hc2 : qL p * (1 - qiL p) + (1 - qL p) = 0 := by
            calc qL p * (1 - qiL p) + (1 - qL p) = 1 - qL p * qiL p := by ring
              _ = 0 := by rw [hq]; ring
          have hc3 : -(qL p * (qiL p - qiL p ^ 2)) - (qL p ^ 2 - qL p) * tL p * -(tiL p * qiL p ^ 2) = 0 := by
            calc -(qL p * (qiL p - qiL p ^ 2)) - (qL p ^ 2 - qL p) * tL p * -(tiL p * qiL p ^ 2)
                = -(qL p * qiL p) + (qL p * qiL p) * qiL p + (tL p * tiL p) * ((qL p * qiL p) ^ 2 - (qL p * qiL p) * qiL p) := by ring
              _ = 0 := by rw [hq, ht]; ring
          calc qL p * (qiL p * eVec p j (i + 1) r + (1 - qiL p) * eVec p j i r -
                  (qiL p - qiL p ^ 2) * eVec p i (i + 1) r) +
                (1 - qL p) * eVec p j i r -
                (qL p ^ 2 - qL p) * tL p * (-(tiL p * qiL p ^ 2) * eVec p i (i + 1) r)
              = (qL p * qiL p) * eVec p j (i + 1) r +
                (qL p * (1 - qiL p) + (1 - qL p)) * eVec p j i r +
                (-(qL p * (qiL p - qiL p ^ 2)) - (qL p ^ 2 - qL p) * tL p * -(tiL p * qiL p ^ 2)) *
                  eVec p i (i + 1) r := by ring
            _ = eVec p j (i + 1) r := by rw [hq, hc2, hc3]; ring
        · by_cases h5 : i = k
          · rw [gen_eVec_c5 p g hjk hk h5, inv_eVec_c4 p g (by omega) (by omega) (by omega) h3]
            change eVec p j i = eVec p j k
            rw [h5]
          · rw [gen_eVec_c6 p g hjk hk h1 h3 h4 h5, inv_eVec_c6 p g hjk hk h1 h3 h4 h5]

private lemma gen_comm_far {n : ℕ} (p : ℕ) (a b : Generator n) (hab : a.val + 2 ≤ b.val) :
    generatorMatrix p a * generatorMatrix p b = generatorMatrix p b * generatorMatrix p a := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have ha : a.val + 1 < n := by have := a.isLt; omega
  have hb : b.val + 1 < n := by have := b.isLt; omega
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set i := a.val
  set l := b.val
  set j := s.val.1.val
  set k := s.val.2.val
  by_cases ha1 : i + 1 = j
  · by_cases hb4 : l + 1 = k
    · conv_lhs =>
        rw [gen_eVec_c4 p b hjk hk hb4 (by omega)]
        simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [gen_eVec_c1 p a (by omega) (by omega) ha1,
          gen_eVec_c1 p a hjk hk ha1,
          gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega)]
      conv_rhs =>
        rw [gen_eVec_c1 p a hjk hk ha1]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
        rw [gen_eVec_c4 p b (by omega) hk hb4 (by omega),
          gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          gen_eVec_c4 p b hjk hk hb4 (by omega)]
      funext r
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · by_cases hb5 : l = k
      · rw [gen_eVec_c5 p b hjk hk hb5,
          gen_eVec_c1 p a (by omega) (by omega) ha1,
          gen_eVec_c1 p a hjk hk ha1,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c5 p b (by omega) hk hb5,
          gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          gen_eVec_c5 p b hjk hk hb5]
      · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) hb4 hb5,
          gen_eVec_c1 p a hjk hk ha1,
          Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c6 p b (by omega) hk (by omega) (by omega) hb4 hb5,
          gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          gen_eVec_c6 p b hjk hk (by omega) (by omega) hb4 hb5]
  · by_cases ha2 : i = j ∧ i + 1 = k
    · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
        gen_eVec_c2 p a hjk hk ha2.1 ha2.2, Matrix.mulVec_smul,
        gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega)]
    · by_cases ha3 : i = j
      · have ha3' : i + 1 ≠ k := fun h => ha2 ⟨ha3, h⟩
        by_cases hb4 : l + 1 = k
        · conv_lhs =>
            rw [gen_eVec_c4 p b hjk hk hb4 (by omega)]
            simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
            rw [gen_eVec_c3 p a (by omega) (by omega) ha3 (by omega),
              gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega)]
          conv_rhs =>
            rw [gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c4 p b (by omega) hk hb4 (by omega)]
        · by_cases hb5 : l = k
          · rw [gen_eVec_c5 p b hjk hk hb5,
              gen_eVec_c3 p a (by omega) (by omega) ha3 (by omega),
              gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c5 p b (by omega) hk hb5]
          · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) hb4 hb5,
              gen_eVec_c3 p a hjk hk ha3 ha3',
              gen_eVec_c6 p b (by omega) hk (by omega) (by omega) hb4 hb5]
      · by_cases ha4 : i + 1 = k
        · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c4 p a hjk hk ha4 ha3,
            Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
            gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c6 p b (by omega) hk (by omega) (by omega) (by omega) (by omega)]
        · by_cases ha5 : i = k
          · rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
              gen_eVec_c5 p a hjk hk ha5,
              gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          · rw [gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]
            by_cases hb1 : l + 1 = j
            · rw [gen_eVec_c1 p b hjk hk hb1,
                Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
                gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega),
                gen_eVec_c6 p a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]
            · by_cases hb2 : l = j ∧ l + 1 = k
              · rw [gen_eVec_c2 p b hjk hk hb2.1 hb2.2, Matrix.mulVec_smul,
                  gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]
              · by_cases hb3 : l = j
                · have hb3' : l + 1 ≠ k := fun h => hb2 ⟨hb3, h⟩
                  rw [gen_eVec_c3 p b hjk hk hb3 hb3',
                    gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega)]
                · by_cases hb4 : l + 1 = k
                  · rw [gen_eVec_c4 p b hjk hk hb4 hb3,
                      Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
                      gen_eVec_c6 p a (by omega) (by omega) ha1 ha3 (by omega) (by omega),
                      gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5,
                      gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega)]
                  · by_cases hb5 : l = k
                    · rw [gen_eVec_c5 p b hjk hk hb5,
                        gen_eVec_c6 p a (by omega) (by omega) ha1 ha3 (by omega) (by omega)]
                    · rw [gen_eVec_c6 p b hjk hk hb1 hb3 hb4 hb5,
                        gen_eVec_c6 p a hjk hk ha1 ha3 ha4 ha5]

private lemma gen_braid_adj {n : ℕ} (p : ℕ) (a b : Generator n) (hab : a.val + 1 = b.val) :
    generatorMatrix p a * generatorMatrix p b * generatorMatrix p a =
      generatorMatrix p b * generatorMatrix p a * generatorMatrix p b := by
  apply matrix_eq_of_mulVec_eVec
  intro s
  have hjk : s.val.1.val < s.val.2.val := s.property
  have hk : s.val.2.val < n := s.val.2.isLt
  have hb : b.val + 1 < n := by have := b.isLt; omega
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  set i := a.val
  set j := s.val.1.val
  set k := s.val.2.val
  -- Split into the 10 cases relative to {i, i+1, i+2}
  by_cases hj0 : j = i
  · by_cases hk1 : k = i + 1
    · -- Case (i, i+1)
      conv_lhs =>
        rw [gen_eVec_c2 p a hjk hk hj0.symm hk1.symm, Matrix.mulVec_smul, Matrix.mulVec_smul,
          gen_eVec_c5 p b hjk hk (by omega),
          gen_eVec_c3 p a (by omega) (by omega) hj0.symm (by omega)]
      conv_rhs =>
        rw [gen_eVec_c5 p b hjk hk (by omega),
          gen_eVec_c3 p a (by omega) (by omega) hj0.symm (by omega),
          gen_eVec_c2 p b (by omega) (by omega) (by omega) (by omega)]
    · by_cases hk2 : k = i + 2
      · -- Case (i, i+2)
        conv_lhs =>
          rw [gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c2 p b (by omega) hk (by omega) (by omega), Matrix.mulVec_smul,
            gen_eVec_c1 p a (by omega) hk (by omega)]
        conv_rhs =>
          rw [gen_eVec_c4 p b hjk hk (by omega) (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c2 p a (by omega) (by omega) hj0.symm (by omega),
            gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c1 p a (by omega) hk (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c5 p b (j := j) (k := b.val) (by omega) (by omega) rfl,
            gen_eVec_c2 p b (j := j + 1) (k := k) (by omega) hk (by omega) (by omega),
            gen_eVec_c4 p b (j := a.val) (k := k) (by omega) hk (by omega) (by omega),
            gen_eVec_c5 p b (j := a.val) (k := b.val) (by omega) (by omega) rfl,
            gen_eVec_c2 p b (j := b.val) (k := k) (by omega) hk rfl (by omega)]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj0, hk2, ← hab, i]
        ring
      · -- Case (i, k) with k > i + 2
        conv_lhs =>
          rw [gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c3 p b (by omega) hk (by omega) (by omega),
            gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega)]
        conv_rhs =>
          rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c3 p a hjk hk hj0.symm (by omega),
            gen_eVec_c3 p b (by omega) hk (by omega) (by omega)]
  · by_cases hj1 : j = i + 1
    · by_cases hk2 : k = i + 2
      · -- Case (i+1, i+2)
        conv_lhs =>
          rw [gen_eVec_c1 p a hjk hk hj1.symm]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c4 p b (by omega) hk (by omega) (by omega),
            gen_eVec_c5 p b (by omega) (by omega) (by omega),
            gen_eVec_c2 p b hjk hk (by omega) (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c2 p a (j := a.val) (k := b.val) (by omega) (by omega) rfl (by omega),
            gen_eVec_c3 p a (j := a.val) (k := k) (by omega) hk rfl (by omega),
            gen_eVec_c1 p a (j := b.val) (k := k) (by omega) hk (by omega),
            gen_eVec_c3 p a (j := a.val) (k := j + 1) (by omega) (by omega) rfl (by omega),
            gen_eVec_c1 p a (j := j) (k := k) hjk hk hj1.symm]
        conv_rhs =>
          rw [gen_eVec_c2 p b hjk hk (by omega) (by omega)]
          simp only [Matrix.mulVec_smul]
          rw [gen_eVec_c1 p a hjk hk hj1.symm]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c4 p b (by omega) hk (by omega) (by omega),
            gen_eVec_c5 p b (by omega) (by omega) (by omega),
            gen_eVec_c2 p b hjk hk (by omega) (by omega)]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj1, hk2, ← hab, i]
        ring
      · -- Case (i+1, k) with k > i + 2
        conv_lhs =>
          rw [gen_eVec_c1 p a hjk hk hj1.symm]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c6 p b (by omega) hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c5 p b (by omega) (by omega) (by omega),
            gen_eVec_c3 p b hjk hk (by omega) (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c3 p a (by omega) hk rfl (by omega),
            gen_eVec_c3 p a (by omega) (by omega) rfl (by omega),
            gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega)]
        conv_rhs =>
          rw [gen_eVec_c3 p b hjk hk (by omega) (by omega),
            gen_eVec_c6 p a (by omega) hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c1 p b (by omega) hk (by omega)]
        funext r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj1, ← hab, i]
    · by_cases hj2 : j = i + 2
      · -- Case (i+2, k) with k > i + 2
        conv_lhs =>
          rw [gen_eVec_c6 p a hjk hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c1 p b hjk hk (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c1 p a (by omega) hk (by omega),
            gen_eVec_c1 p a (by omega) (by omega) (by omega),
            gen_eVec_c6 p a hjk hk (by omega) (by omega) (by omega) (by omega)]
        conv_rhs =>
          rw [gen_eVec_c1 p b hjk hk (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c1 p a (by omega) hk (by omega),
            gen_eVec_c1 p a (by omega) (by omega) (by omega),
            gen_eVec_c6 p a hjk hk (by omega) (by omega) (by omega) (by omega)]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          rw [gen_eVec_c6 p b (by omega) hk (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c5 p b (by omega) (by omega) (by omega),
            gen_eVec_c3 p b (by omega) hk (by omega) (by omega),
            gen_eVec_c4 p b (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c2 p b (by omega) (by omega) (by omega) (by omega),
            gen_eVec_c1 p b hjk hk (by omega)]
        funext r
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hj2, ← hab, i]
        ring
      · -- Now j ∉ {i, i+1, i+2}. Split on k ∈ {i, i+1, i+2} vs outside.
        by_cases hk0 : k = i
        · -- Case (j, i) with j < i
          conv_lhs =>
            rw [gen_eVec_c5 p a hjk hk hk0.symm,
              gen_eVec_c5 p b (by omega) (by omega) (by omega),
              gen_eVec_c6 p a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          conv_rhs =>
            rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
              gen_eVec_c5 p a hjk hk hk0.symm,
              gen_eVec_c5 p b (by omega) (by omega) (by omega)]
        · by_cases hk1 : k = i + 1
          · -- Case (j, i+1) with j < i
            conv_lhs =>
              rw [gen_eVec_c4 p a hjk hk hk1.symm (Ne.symm hj0)]
              simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
              rw [gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                gen_eVec_c5 p b hjk hk (by omega),
                gen_eVec_c5 p b (by omega) hk (by omega)]
              simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
              rw [gen_eVec_c5 p a (by omega) (by omega) rfl,
                gen_eVec_c6 p a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                gen_eVec_c3 p a (by omega) (by omega) rfl (by omega)]
            conv_rhs =>
              rw [gen_eVec_c5 p b hjk hk (by omega),
                gen_eVec_c6 p a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                gen_eVec_c4 p b (by omega) (by omega) (by omega) (by omega)]
            funext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk1, ← hab, i]
          · by_cases hk2 : k = i + 2
            · -- Case (j, i+2) with j < i
              conv_lhs =>
                rw [gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c4 p b hjk hk (by omega) (by omega)]
                simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [gen_eVec_c4 p a (by omega) (by omega) (by omega) (Ne.symm hj0),
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c1 p a (by omega) hk (by omega)]
              conv_rhs =>
                rw [gen_eVec_c4 p b hjk hk (by omega) (by omega)]
                simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [gen_eVec_c4 p a (by omega) (by omega) (by omega) (Ne.symm hj0),
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c1 p a (by omega) hk (by omega)]
                simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
                rw [gen_eVec_c6 p b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                  gen_eVec_c5 p b (by omega) (by omega) (by omega),
                  gen_eVec_c5 p b (by omega) (by omega) (by omega),
                  gen_eVec_c4 p b hjk hk (by omega) (by omega),
                  gen_eVec_c4 p b (by omega) hk (by omega) (by omega),
                  gen_eVec_c2 p b (by omega) hk (by omega) (by omega)]
              funext r
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hk2, ← hab, i]
              ring
            · -- Case disjoint from {i, i+1, i+2}
              conv_lhs =>
                rw [gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0)]
              conv_rhs =>
                rw [gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega),
                  gen_eVec_c6 p a hjk hk (by omega) (Ne.symm hj0) (by omega) (Ne.symm hk0),
                  gen_eVec_c6 p b hjk hk (by omega) (by omega) (by omega) (by omega)]

private def genUnit {n : ℕ} (p : ℕ) (g : Generator n) : (Matrices n p)ˣ :=
  { val := generatorMatrix p g
    inv := generatorMatrixInv p g
    val_inv := gen_mul_inv p g
    inv_val := inv_mul_gen p g }

private def lkbHom (n p : ℕ) : BraidGroup n →* (Matrices n p)ˣ :=
  PresentedGroup.toGroup (f := genUnit p) <| by
    intro w hw
    rcases hw with ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simpa [genUnit] using gen_comm_far p i j hij
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simpa [genUnit] using gen_braid_adj p i j hij

end

end OMA.MO429329LKB

theorem OMA.solution : OMA.R_mo_429329_R1.H1 := by
  intro n p _ _
  refine ⟨OMA.MO429329LKB.lkbHom n p, fun i => ?_⟩
  simp [OMA.MO429329LKB.lkbHom, OMA.MO429329LKB.genUnit, PresentedGroup.toGroup.of]
