import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R2.H3
-- Credit: @tctx

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R2

theorem chain_of_balance {n z : ℕ} (hn : n ≠ 0)
    (prod : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hz : z=17 ∨ z=257) (five : 5 ∣ n)
    (sole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ z → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ z → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n) ∧ (∀ p q : ℕ, p.Prime → q.Prime → p≠2 → q≠2 → p≠z → q≠z → p≠q → p∣n → q∣n → ¬(5∣p+1 ∧ 5∣q+1)) := by
  let f := fun p : ℕ => 1+p^n.factorization p
  have bal : ∏ p ∈ n.primeFactors, f p = 2*n := prod
  have mem {p : ℕ} (hp : p.Prime) (d : p ∣ n) :=
    Nat.mem_primeFactors.mpr ⟨hp,d,hn⟩
  have simple {p : ℕ} (hp : p.Prime) (p2 : p≠2) (pz : p≠z) (d : p ∣ n) :
      f p = p+1 := by
    have small : ¬ 2 ≤ n.factorization p := fun hh =>
      pz ((sole p).mp ⟨hp,p2,(hp.pow_dvd_iff_le_factorization hn).mpr hh⟩)
    have pos := hp.factorization_pos_of_dvd hn d
    simp [f, show n.factorization p = 1 by omega, Nat.add_comm]
  have sf := simple (p:=5) (by decide) (by decide) (by omega) five
  have pair {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (p2 : p≠2) (q2 : q≠2)
      (pz : p≠z) (qz : q≠z) (pq : p≠q) (pn : p ∣ n) (qn : q ∣ n) :
      (p+1)*(q+1) ∣ 2*n := by
    have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
      intro r hr
      rcases Finset.mem_insert.mp hr with eq | eq
      · subst r; exact mem pp pn
      · obtain rfl := Finset.mem_singleton.mp eq; exact mem qq qn
    have h := Finset.prod_dvd_prod_of_subset _ _ f sub
    simpa only [bal,Finset.prod_pair pq,simple pp p2 pz pn,simple qq q2 qz qn] using h
  constructor
  swap
  · intro p q pp qq p2 q2 pz qz pq pn qn both
    have h := (Nat.mul_dvd_mul both.1 both.2).trans (pair pp qq p2 q2 pz qz pq pn qn)
    have sq : 5^2 ∣ n := by omega
    have := (sole 5).mp ⟨by decide,by decide,sq⟩
    omega
  refine ⟨?_,?_,?_⟩
  · intro p hp p2 pz d
    rw [← bal, ← simple hp p2 pz d]
    exact Finset.dvd_prod_of_mem f (mem hp d)
  · intro p hp p2 p5 pz residue d
    have pair := pair hp (by decide : Nat.Prime 5) p2 (by decide) pz (by omega) p5 d five
    have t : 3 ∣ p+1 := by omega
    have both : 3*6 ∣ (p+1)*6 := Nat.mul_dvd_mul t (dvd_refl 6)
    have h := both.trans pair
    have sq : 3^2 ∣ n := by omega
    have := (sole 3).mp ⟨by decide,by decide,sq⟩
    omega
  · intro sq
    have := (sole 7).mp ⟨by decide,by decide,sq⟩
    omega


private theorem seed_at_odd {b p u : ℕ} (ou : Odd u) (hp : p ∣ b+1) : p ∣ b^u+1 :=
  hp.trans (by simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow b 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_2 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 17^(2*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^2) (p := 29) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 29 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 29 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_4 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (hd : (∀ p q : ℕ, p.Prime → q.Prime → p≠2 → q≠2 → p≠17 → q≠17 → p≠q → p∣n → q∣n → ¬(5∣p+1 ∧ 5∣q+1))) (ou : Odd u)
    (seed : 17^(4*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^4) (p := 41761) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 41761 2 by decide).dvd_of_dvd_mul_left init
  have s0 := h.1 41761 (by norm_num) (by decide) (by decide) h0
  have h1 := (show Nat.Coprime 157 2 by decide).dvd_of_dvd_mul_left ((show 157 ∣ (41761+1:ℕ) by decide).trans s0)
  have s1 := h.1 157 (by norm_num) (by decide) (by decide) h1
  have h2 := (show Nat.Coprime 79 2 by decide).dvd_of_dvd_mul_left ((show 79 ∣ (157+1:ℕ) by decide).trans s1)
  have a := (show Nat.Coprime 19 2 by decide).dvd_of_dvd_mul_left ((show 19 ∣ (41761+1:ℕ) by decide).trans s0)
  exact hd 19 79 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) a h2 ⟨by decide,by decide⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_8 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 17^(8*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^8) (p := 18913) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 18913 2 by decide).dvd_of_dvd_mul_left init
  have s0 := h.1 18913 (by norm_num) (by decide) (by decide) h0
  have h1 := (show Nat.Coprime 49 2 by decide).dvd_of_dvd_mul_left ((show 49 ∣ (18913+1:ℕ) by decide).trans s0)
  exact h.2.2 h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_16 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 17^(16*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^16) (p := 257) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 257 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 257 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_32 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 17^(32*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^32) (p := 1409) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 1409 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 1409 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_64 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 17^(64*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^64) (p := 138497) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 138497 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 138497 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_17_128 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 17^(128*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (17 : ℕ)^128) (p := 3329) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 3329 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 3329 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

theorem exponent_17 {e n : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 17 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 17 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (hd : (∀ p q : ℕ, p.Prime → q.Prime → p≠2 → q≠2 → p≠17 → q≠17 → p≠q → p∣n → q∣n → ¬(5∣p+1 ∧ 5∣q+1))) (even : Even e) (seed : 17^e+1 ∣ 2*n) : 256 ∣ e := by
  have d2 : 2 ∣ e := even_iff_two_dvd.mp even
  have d4 : 4 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d2
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_2 h odd (eq ▸ seed)
  have d8 : 8 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d4
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_4 h hd odd (eq ▸ seed)
  have d16 : 16 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d8
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_8 h odd (eq ▸ seed)
  have d32 : 32 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d16
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_16 h odd (eq ▸ seed)
  have d64 : 64 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d32
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_32 h odd (eq ▸ seed)
  have d128 : 128 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d64
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_64 h odd (eq ▸ seed)
  have d256 : 256 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d128
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_17_128 h odd (eq ▸ seed)
  exact d256

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_2 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(2*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^2) (p := 1321) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 1321 2 by decide).dvd_of_dvd_mul_left init
  have s0 := h.1 1321 (by norm_num) (by decide) (by decide) h0
  have h1 := (show Nat.Coprime 661 2 by decide).dvd_of_dvd_mul_left ((show 661 ∣ (1321+1:ℕ) by decide).trans s0)
  have s1 := h.1 661 (by norm_num) (by decide) (by decide) h1
  have h2 := (show Nat.Coprime 331 2 by decide).dvd_of_dvd_mul_left ((show 331 ∣ (661+1:ℕ) by decide).trans s1)
  have s2 := h.1 331 (by norm_num) (by decide) (by decide) h2
  have h3 := (show Nat.Coprime 83 2 by decide).dvd_of_dvd_mul_left ((show 83 ∣ (331+1:ℕ) by decide).trans s2)
  exact h.2.1 83 (by norm_num) (by decide) (by decide) (by decide) (by decide) h3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_4 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(4*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^4) (p := 17) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 17 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 17 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_8 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(8*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^8) (p := 1601) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 1601 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 1601 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_16 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(16*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^16) (p := 97) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 97 2 by decide).dvd_of_dvd_mul_left init
  have s0 := h.1 97 (by norm_num) (by decide) (by decide) h0
  have h1 := (show Nat.Coprime 49 2 by decide).dvd_of_dvd_mul_left ((show 49 ∣ (97+1:ℕ) by decide).trans s0)
  exact h.2.2 h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_32 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(32*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^32) (p := 80897) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 80897 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 80897 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_64 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(64*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^64) (p := 769) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 769 2 by decide).dvd_of_dvd_mul_left init
  have s0 := h.1 769 (by norm_num) (by decide) (by decide) h0
  have h1 := (show Nat.Coprime 11 2 by decide).dvd_of_dvd_mul_left ((show 11 ∣ (769+1:ℕ) by decide).trans s0)
  exact h.2.1 11 (by norm_num) (by decide) (by decide) (by decide) (by decide) h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem co_257_128 {n u : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (ou : Odd u)
    (seed : 257^(128*u)+1 ∣ 2*n) : False := by
  rw [pow_mul] at seed
  have init := (seed_at_odd (b := (257 : ℕ)^128) (p := 19978241) ou (by decide)).trans seed
  have h0 := (show Nat.Coprime 19978241 2 by decide).dvd_of_dvd_mul_left init
  exact h.2.1 19978241 (by norm_num) (by decide) (by decide) (by decide) (by decide) h0

theorem exponent_257 {e n : ℕ} (h : ((∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ∣ n → p+1 ∣ 2*n) ∧ (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ≠ 257 → p%3=2 → ¬ p ∣ n) ∧ ¬49∣n)) (even : Even e) (seed : 257^e+1 ∣ 2*n) : 256 ∣ e := by
  have d2 : 2 ∣ e := even_iff_two_dvd.mp even
  have d4 : 4 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d2
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_2 h odd (eq ▸ seed)
  have d8 : 8 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d4
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_4 h odd (eq ▸ seed)
  have d16 : 16 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d8
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_8 h odd (eq ▸ seed)
  have d32 : 32 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d16
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_16 h odd (eq ▸ seed)
  have d64 : 64 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d32
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_32 h odd (eq ▸ seed)
  have d128 : 128 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d64
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_64 h odd (eq ▸ seed)
  have d256 : 256 ∣ e := by
    by_contra hbad
    obtain ⟨u,eq⟩ := d128
    have odd : Odd u := Nat.odd_iff.mpr (by omega)
    exact co_257_128 h odd (eq ▸ seed)
  exact d256


theorem full_exponent {n z : ℕ} (hn : n ≠ 0)
    (prod : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hz : z=17 ∨ z=257) (five : 5 ∣ n)
    (sole : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (even : Even (n.factorization z)) : 256 ∣ n.factorization z := by
  obtain ⟨h,hd⟩ := chain_of_balance hn prod hz five sole
  obtain ⟨zp,_,zsq⟩ := (sole z).mpr rfl
  have zm : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨zp,(dvd_pow_self z (by decide : 2 ≠ 0)).trans zsq,hn⟩
  have sn := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) zm
  rw [prod,Nat.add_comm] at sn
  rcases hz with rfl|rfl
  · exact exponent_17 h hd even sn
  · exact exponent_257 h even sn

theorem normalized_balance {A B x : ℕ} (ha : 0<A) (hx : 0<x)
    (eq : A*(x+1) = B*x) :
    A / A.gcd B = x ∧ B / A.gcd B = x+1 ∧ A.gcd B = B-A := by
  have cop : x.Coprime (x+1) := by simp
  have dx : x ∣ A*(x+1) := eq ▸ dvd_mul_left x B
  obtain ⟨k,eqA⟩ := cop.dvd_of_dvd_mul_right dx
  have hk : 0<k := by
    by_contra! h; have : k=0 := by omega
    simp [this] at eqA; omega
  have eqB : B = (x+1)*k := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [←eq,eqA]
    ring
  have g : A.gcd B = k := by
    rw [eqA,eqB,Nat.gcd_mul_right]
    simp
  rw [g,eqA,eqB,Nat.mul_div_cancel _ hk,Nat.mul_div_cancel _ hk, Nat.add_mul, one_mul]
  omega


theorem repeated_root_class {n z e p : ℕ} (hz : z=17 ∨ z=257) (he : 256 ∣ e)
    (pp : p.Prime) (p2 : p ≠ 2) (seed : p ∣ z^e+1) (sn : z^e+1 ∣ 2*n)
    (forbid : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 5 → r ≠ z → r%3=2 → ¬r∣n) :
    p%1536=1 ∧ 7681 ≤ p := by
  obtain ⟨t,rfl⟩ := he
  have dd : p ∣ (z^t)^(2^8)+1 := by
    rw [←pow_mul, Nat.mul_comm t]; exact seed
  obtain ⟨u,hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 dd
  have form : p=u*512+1 := hu
  have pn := (pp.dvd_mul.mp (seed.trans sn)).resolve_left
    (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  have large := pp.one_lt
  have nd : ¬3∣p := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    omega
  have r1 : p%3 ≠ 2 := fun bad =>
    forbid p pp p2 (by omega) (by rcases hz with rfl|rfl <;> omega) bad pn
  have congr : p%1536=1 := by omega
  refine ⟨congr,?_⟩
  by_contra! h
  have cases : p=1537 ∨ p=3073 ∨ p=4609 ∨ p=6145 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at pp


theorem recover_binary {a z e : ℕ} {P : Finset ℕ} (ap : 0<a)
    (hz : z=17 ∨ z=257) (hp : ∀ p∈P, p.Prime ∧ p≠2)
    (eq : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p)) :
    (∏ p∈P,(p+1)).factorization 2 = a := by
  let T := ∏ p∈P,(p+1)
  let Q := ∏ p∈P,p
  have tp : 0<T := Finset.prod_pos fun _ _ => Nat.zero_lt_succ _
  have qp : 0<Q := Finset.prod_pos fun p h => (hp p h).1.pos
  have zp : 0<z^e := pow_pos (by omega : 0<z) _
  have oddQ : Odd Q := Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun p h => (hp p h).1.odd_of_ne_two (hp p h).2)
  have zeroOdd {v : ℕ} (hv : Odd v) : v.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨r,hr⟩ := hv; omega)
  have zm : z^e ≡ 1 [MOD 4] := by
    have h : z ≡ 1 [MOD 4] := by rcases hz with rfl|rfl <;> decide
    simpa only [one_pow] using h.pow e
  change z^e%4=1 at zm
  obtain ⟨t,ht⟩ : ∃ t : ℕ, 1+z^e = 2*(2*t+1) := ⟨z^e/4,by omega⟩
  have vd : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
  have vx : (z^e).factorization 2 = 0 := zeroOdd (Nat.odd_iff.mpr (by omega))
  have vb : (2^a+1).factorization 2 = 0 := zeroOdd (Nat.odd_iff.mpr (by omega))
  have vt : (2*t+1).factorization 2 = 0 := zeroOdd ⟨t,rfl⟩
  have vQ := zeroOdd oddQ
  change (2^a+1)*(1+z^e)*T = 2^(a+1)*z^e*Q at eq
  rw [ht] at eq
  have v := congrArg (fun w : ℕ => w.factorization 2) eq
  have add {b c : ℕ} (hb : 0<b) (hc : 0<c) :
      (b*c).factorization 2 = b.factorization 2 + c.factorization 2 := by
    simp [Nat.factorization_mul hb.ne' hc.ne']
  rw [add (b:=(2^a+1)*(2*(2*t+1))) (by positivity) tp,
      add (b:=2^a+1) (c:=2*(2*t+1)) (by positivity) (by positivity),
      add (b:=2) (c:=2*t+1) (by decide) (by positivity),
      add (b:=2^(a+1)*z^e) (by positivity) qp,add (b:=2^(a+1)) (by positivity) zp,
      Nat.factorization_pow_self Nat.prime_two, vx,vb,vt,vQ] at v
  have v2 : Nat.factorization 2 2 = 1 := Nat.prime_two.factorization_self
  change T.factorization 2 = a
  omega


/-- Bound the binary exponent using the reduced fraction determined by the simple primes. -/
def H1 : Prop := ∃ M : ℕ, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 17) → 3 ∈ P → 5 ∈ P → 7 ∈ P →
    let a := (∏ p ∈ P, (p+1)).factorization 2
    let A := (2^a+1) * ∏ p ∈ P, (p+1)
    let B := 2^(a+1) * ∏ p ∈ P, p
    let G := A.gcd B
    let U := A/G
    a % 8 = 4 → G = B-A →
    U = 17^(U.factorization 17) → 256 ∣ U.factorization 17 → 256 ≤ U.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ B/G → p%1536=1 ∧ 7681 ≤ p) →
    a ≤ M

/-- Bound the binary exponent using the reduced fraction determined by the simple primes. -/
def H2 : Prop := ∃ M : ℕ, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257) → 3 ∈ P → 5 ∈ P → 7 ∈ P →
    let a := (∏ p ∈ P, (p+1)).factorization 2
    let A := (2^a+1) * ∏ p ∈ P, (p+1)
    let B := 2^(a+1) * ∏ p ∈ P, p
    let G := A.gcd B
    let U := A/G
    a % 16 = 8 → G = B-A →
    U = 257^(U.factorization 257) → 256 ∣ U.factorization 257 → 256 ≤ U.factorization 257 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ B/G → p%1536=1 ∧ 7681 ≤ p) →
    a ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2.H3 := by
  rintro ⟨M1,h1⟩ ⟨M2,h2⟩
  refine ⟨max M1 M2,?_⟩
  intro n hn z hz hcase sole even _ n3 n5 n7
  have zcase : z=17 ∨ z=257 := hcase.imp And.right And.right
  have z2 : z≠2 := by omega
  obtain ⟨zd,simples⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' sole
  have zm := Nat.mem_primeFactors.mpr ⟨hz,zd,hn.2.ne'⟩
  obtain ⟨ps,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn zm z2 simples
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have pp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ z := by
    intro p hp
    exact ⟨(ps p hp).1,(ps p hp).2,by simpa using (Finset.mem_filter.mp hp).2⟩
  have mem {p : ℕ} (pr : p.Prime) (lo : p ≠ 2) (hi : p ≤ 7) (dv : p∣n) : p∈P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨lo,Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩⟩,
      by simp only [Finset.mem_singleton]; omega⟩
  have p3 := mem (by decide : Nat.Prime 3) (by decide) (by decide) n3
  have p5 := mem (by decide : Nat.Prime 5) (by decide) (by decide) n5
  have p7 := mem (by decide : Nat.Prime 7) (by decide) (by decide) n7
  let a := padicValNat 2 n
  let e := n.factorization z
  let A := (2^a+1) * ∏ p ∈ P, (p+1)
  let B := 2^(a+1) * ∏ p ∈ P, p
  let x := z^e
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change (2^a+1)*(1+x)*(∏ p ∈ P,(p+1)) = 2^(a+1)*x*(∏ p ∈ P,p) at bal
  have eq : A*(x+1)=B*x := by
    calc
      A*(x+1) = (2^a+1)*(1+x)*(∏ p ∈ P,(p+1)) := by dsimp only [A]; ac_rfl
      _ = 2^(a+1)*x*(∏ p ∈ P,p) := bal
      _ = B*x := by dsimp only [B]; ac_rfl
  have posA : 0 < A := Nat.mul_pos (Nat.zero_lt_succ _)
    (Finset.prod_pos fun _ _ => Nat.zero_lt_succ _)
  have posx : 0 < x := pow_pos hz.pos _
  obtain ⟨u,v,gap⟩ := normalized_balance posA posx eq
  have prod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
  have e256 := full_exponent hn.2.ne' prod zcase n5 sole even
  have val : (A/A.gcd B).factorization z = e := by
    rw [u]; simp [x,hz.factorization_pow]
  have hpwr : A/A.gcd B = z^((A/A.gcd B).factorization z) := by rw [val,u]
  have hv256 : 256 ∣ (A/A.gcd B).factorization z := val ▸ e256
  have ep : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' zd
  have eb : 256 ≤ (A/A.gcd B).factorization z := by rw [val]; omega
  have sn := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) zm
  rw [prod,Nat.add_comm] at sn
  obtain ⟨chain,_⟩ := chain_of_balance hn.2.ne' prod zcase n5 sole
  have roots : ∀ p : ℕ, p.Prime → p≠2 → p ∣ B/A.gcd B → p%1536=1 ∧ 7681 ≤ p := by
    intro p pr po dm
    rw [v] at dm
    exact repeated_root_class zcase e256 pr po dm sn chain.2.1
  have ap : 0<a := by
    change 0 < padicValNat 2 n
    rcases hcase with ⟨hm,_⟩|⟨hm,_⟩ <;> omega
  have av := recover_binary ap zcase ps bal
  rcases hcase with ⟨ha,rfl⟩|⟨ha,rfl⟩
  · have h := h1 P pp p3 p5 p7
    dsimp only at h
    rw [av] at h
    exact le_trans (h ha gap hpwr hv256 eb roots) (le_max_left _ _)
  · have h := h2 P pp p3 p5 p7
    dsimp only at h
    rw [av] at h
    exact le_trans (h ha gap hpwr hv256 eb roots) (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R2_H3_R2
