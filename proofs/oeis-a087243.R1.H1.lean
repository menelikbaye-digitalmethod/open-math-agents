import OMAReductions.R_oeis_a087243_R1
import Mathlib

/-!
The finite range of A087243: for every `k ≤ 500` a prime `p > 2 * k` with `p - 2 * k` prime.
The witness `p` is packed in ten bits of one numeral and the kernel checks both primality
conditions.
-/

/-- The witness table: ten bits of `W` per `k`, starting at `k = 1`. -/
private def W : ℕ :=
  0xfd7f1fc7e5f97e5f7fdff7ff5f5fd7f5fd1f47d1f2fcbf1fc7f1fcbf1fc7f2fb9ee7b9ecfb3ecfadeb7a9ea7a9eb7a1e87a1ea7a1e5f97e5fa1e3f8fe2f8be2f8fe2f8be3f8be2fa1ddf77dcf71dc76ddb76ddc76ddb771d7f5fd6f59d6755d5755d6755d5759d1f47d1f55d1f3dcef3bcdf35cd735cdf35caf29ca729caf29ca71dc771dcaf1dc4f13c4f1dc4f13ca705c1701c0701c16f9be6f5bd6f5bbeefbbef9b9ee7b8ee3b8eddb76ddb5ed7b5ef9b3ecfb3ed7b3ec5b16c5b3ebdaf6bdb16bdaceb3acebdaaeabaaea5a96a1a86a1a96a1a8695a4e93a4e8da368da1e87a0e81a0681a0e819de779de819de779ae699a6659966597e5f97e5995e5795e519465192e4b92e5992e41906418ee398e6398ce338ce2d8b62d8ee2d88e2388e1d8761d8ce1d8762d8761d82e098260982e09825fd7f5fd7ddf77cdf37cdf77adeb79de779deb77ddf77de777ddf74dd373dcd735c9725c9735c1705c16edbb6ddb76ddb16bdaf6bdb16bda568da368da568d996659968d916458d6358d64585615855fd7f5ed7b5ed755d5755bd6f5bd8559d6759d615855d56d5b56d5d56d515455152d4b52d6152d4b56d3d4f5394dd374cd334cd374cd334dd25495254cd2546d19465154551543d0d4350d41d0741d01405013ecfb3ed0f3ecf13bcef3bce93a4e538ce337cdf37ce337cdf34cd334ce934cd331cc5314c12fcbf2fcc12fcb52ccb32ccad2b4ad29ca728ca328c9d2749d25c952549525c9522c892248920c831fc7f1fc831fc7f20c711c46d1ac6b19c651946118461194591645914c5313c4f13c4911c4710c4310c3d0ec3b0ec350d4350bc2f0ac290a4250942507c1d0741d05c1704c110440d02c0b01c05

/-- The witness `p` for `k`. -/
private def pw (k : ℕ) : ℕ := W >>> (10 * (k - 1)) &&& 1023

set_option maxHeartbeats 4000000 in
private theorem cert (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 500) :
    (pw k).Prime ∧ 2 * k < pw k ∧ (pw k - 2 * k).Prime := by
  interval_cases k <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a087243_R1.H1 := by
  intro n h1 he hn
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by obtain ⟨r, hr⟩ := he; omega⟩
  obtain ⟨hp, hlt, hq⟩ := cert k (by omega) (by omega)
  exact ⟨pw k, hp, hlt, hq⟩
