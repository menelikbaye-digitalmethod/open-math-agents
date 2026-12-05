import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1
import Mathlib.Tactic.NormNum.Prime

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H3.R1.H1.R1.H1
-- Credit: @0xQueenQ

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1

private theorem primeDivisorFromPeriodicResidue (base p period r e : ℕ) (hp : 0 < p)
    (cycle : base^period%p = 1 % p)
    (atResidue : base^r%p = p-1)
    (sameResidue : e%period=r) : p ∣ base^e+1 := by
  have periodic : base^period ≡ 1 [MOD p] := cycle
  have divisible : p ∣ base^r+1 := by
    by_cases one : p = 1
    · simp [one]
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, atResidue, Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [show p-1+1=p by omega, Nat.mod_self]
  have reduced : base^e ≡ base^r [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div e period, sameResidue, pow_add, pow_mul]
    simpa using (periodic.pow (e/period)).mul_left (base^r)
  exact ((reduced.add_right 1).dvd_iff (dvd_refl p)).mpr divisible


private theorem squareMod (b q k r : ℕ) (h : b^k%q=r) :
    b^(k+k)%q=(r*r)%q := by
  rw [pow_add, Nat.mul_mod, h]

private theorem seedResidues80897 : 257^64%80897=1%80897 ∧ 257^32%80897=80897-1 := by
  have s0 : 257^1%80897=257 := by decide
  have s1 : 257^2%80897=66049 := by
    have eq := (squareMod 257 80897 1 257 s0).trans (by decide : (257*257)%80897=66049)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%80897=18779 := by
    have eq := (squareMod 257 80897 2 66049 s1).trans (by decide : (66049*66049)%80897=18779)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%80897=20818 := by
    have eq := (squareMod 257 80897 4 18779 s2).trans (by decide : (18779*18779)%80897=20818)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%80897=23895 := by
    have eq := (squareMod 257 80897 8 20818 s3).trans (by decide : (20818*20818)%80897=23895)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%80897=80896 := by
    have eq := (squareMod 257 80897 16 23895 s4).trans (by decide : (23895*23895)%80897=80896)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%80897=1 := by
    have eq := (squareMod 257 80897 32 80896 s5).trans (by decide : (80896*80896)%80897=1)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  exact ⟨s6, s5⟩

private theorem seedResidues769 : 257^128%769=1%769 ∧ 257^64%769=769-1 := by
  have s0 : 257^1%769=257 := by decide
  have s1 : 257^2%769=684 := by
    have eq := (squareMod 257 769 1 257 s0).trans (by decide : (257*257)%769=684)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%769=304 := by
    have eq := (squareMod 257 769 2 684 s1).trans (by decide : (684*684)%769=304)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%769=136 := by
    have eq := (squareMod 257 769 4 304 s2).trans (by decide : (304*304)%769=136)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%769=40 := by
    have eq := (squareMod 257 769 8 136 s3).trans (by decide : (136*136)%769=40)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%769=62 := by
    have eq := (squareMod 257 769 16 40 s4).trans (by decide : (40*40)%769=62)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%769=768 := by
    have eq := (squareMod 257 769 32 62 s5).trans (by decide : (62*62)%769=768)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%769=1 := by
    have eq := (squareMod 257 769 64 768 s6).trans (by decide : (768*768)%769=1)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  exact ⟨s7, s6⟩

private theorem seedResidues7681 : 257^256%7681=1%7681 ∧ 257^128%7681=7681-1 := by
  have s0 : 257^1%7681=257 := by decide
  have s1 : 257^2%7681=4601 := by
    have eq := (squareMod 257 7681 1 257 s0).trans (by decide : (257*257)%7681=4601)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%7681=365 := by
    have eq := (squareMod 257 7681 2 4601 s1).trans (by decide : (4601*4601)%7681=365)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%7681=2648 := by
    have eq := (squareMod 257 7681 4 365 s2).trans (by decide : (365*365)%7681=2648)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%7681=6832 := by
    have eq := (squareMod 257 7681 8 2648 s3).trans (by decide : (2648*2648)%7681=6832)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%7681=6468 := by
    have eq := (squareMod 257 7681 16 6832 s4).trans (by decide : (6832*6832)%7681=6468)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%7681=4298 := by
    have eq := (squareMod 257 7681 32 6468 s5).trans (by decide : (6468*6468)%7681=4298)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%7681=7680 := by
    have eq := (squareMod 257 7681 64 4298 s6).trans (by decide : (4298*4298)%7681=7680)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%7681=1 := by
    have eq := (squareMod 257 7681 128 7680 s7).trans (by decide : (7680*7680)%7681=1)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  exact ⟨s8, s7⟩

private theorem seedResidues25601 : 257^512%25601=1%25601 ∧ 257^256%25601=25601-1 := by
  have s0 : 257^1%25601=257 := by decide
  have s1 : 257^2%25601=14847 := by
    have eq := (squareMod 257 25601 1 257 s0).trans (by decide : (257*257)%25601=14847)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%25601=8799 := by
    have eq := (squareMod 257 25601 2 14847 s1).trans (by decide : (14847*14847)%25601=8799)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%25601=4977 := by
    have eq := (squareMod 257 25601 4 8799 s2).trans (by decide : (8799*8799)%25601=4977)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%25601=14362 := by
    have eq := (squareMod 257 25601 8 4977 s3).trans (by decide : (4977*4977)%25601=14362)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%25601=25388 := by
    have eq := (squareMod 257 25601 16 14362 s4).trans (by decide : (14362*14362)%25601=25388)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%25601=19768 := by
    have eq := (squareMod 257 25601 32 25388 s5).trans (by decide : (25388*25388)%25601=19768)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%25601=160 := by
    have eq := (squareMod 257 25601 64 19768 s6).trans (by decide : (19768*19768)%25601=160)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%25601=25600 := by
    have eq := (squareMod 257 25601 128 160 s7).trans (by decide : (160*160)%25601=25600)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  have s9 : 257^512%25601=1 := by
    have eq := (squareMod 257 25601 256 25600 s8).trans (by decide : (25600*25600)%25601=1)
    rw [show 256+256=512 by rfl] at eq
    exact eq
  exact ⟨s9, s8⟩

private theorem seedResidues40961 : 257^1024%40961=1%40961 ∧ 257^512%40961=40961-1 := by
  have s0 : 257^1%40961=257 := by decide
  have s1 : 257^2%40961=25088 := by
    have eq := (squareMod 257 40961 1 257 s0).trans (by decide : (257*257)%40961=25088)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%40961=1018 := by
    have eq := (squareMod 257 40961 2 25088 s1).trans (by decide : (25088*25088)%40961=1018)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%40961=12299 := by
    have eq := (squareMod 257 40961 4 1018 s2).trans (by decide : (1018*1018)%40961=12299)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%40961=37389 := by
    have eq := (squareMod 257 40961 8 12299 s3).trans (by decide : (12299*12299)%40961=37389)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%40961=20313 := by
    have eq := (squareMod 257 40961 16 37389 s4).trans (by decide : (37389*37389)%40961=20313)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%40961=17816 := by
    have eq := (squareMod 257 40961 32 20313 s5).trans (by decide : (20313*20313)%40961=17816)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%40961=3067 := by
    have eq := (squareMod 257 40961 64 17816 s6).trans (by decide : (17816*17816)%40961=3067)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%40961=26420 := by
    have eq := (squareMod 257 40961 128 3067 s7).trans (by decide : (3067*3067)%40961=26420)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  have s9 : 257^512%40961=40960 := by
    have eq := (squareMod 257 40961 256 26420 s8).trans (by decide : (26420*26420)%40961=40960)
    rw [show 256+256=512 by rfl] at eq
    exact eq
  have s10 : 257^1024%40961=1 := by
    have eq := (squareMod 257 40961 512 40960 s9).trans (by decide : (40960*40960)%40961=1)
    rw [show 512+512=1024 by rfl] at eq
    exact eq
  exact ⟨s10, s9⟩

private theorem seedResidues114689 : 257^4096%114689=1%114689 ∧ 257^2048%114689=114689-1 := by
  have s0 : 257^1%114689=257 := by decide
  have s1 : 257^2%114689=66049 := by
    have eq := (squareMod 257 114689 1 257 s0).trans (by decide : (257*257)%114689=66049)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%114689=44908 := by
    have eq := (squareMod 257 114689 2 66049 s1).trans (by decide : (66049*66049)%114689=44908)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%114689=37088 := by
    have eq := (squareMod 257 114689 4 44908 s2).trans (by decide : (44908*44908)%114689=37088)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%114689=54567 := by
    have eq := (squareMod 257 114689 8 37088 s3).trans (by decide : (37088*37088)%114689=54567)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%114689=1671 := by
    have eq := (squareMod 257 114689 16 54567 s4).trans (by decide : (54567*54567)%114689=1671)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%114689=39705 := by
    have eq := (squareMod 257 114689 32 1671 s5).trans (by decide : (1671*1671)%114689=39705)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%114689=86720 := by
    have eq := (squareMod 257 114689 64 39705 s6).trans (by decide : (39705*39705)%114689=86720)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%114689=85981 := by
    have eq := (squareMod 257 114689 128 86720 s7).trans (by decide : (86720*86720)%114689=85981)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  have s9 : 257^512%114689=108799 := by
    have eq := (squareMod 257 114689 256 85981 s8).trans (by decide : (85981*85981)%114689=108799)
    rw [show 256+256=512 by rfl] at eq
    exact eq
  have s10 : 257^1024%114689=56022 := by
    have eq := (squareMod 257 114689 512 108799 s9).trans (by decide : (108799*108799)%114689=56022)
    rw [show 512+512=1024 by rfl] at eq
    exact eq
  have s11 : 257^2048%114689=114688 := by
    have eq := (squareMod 257 114689 1024 56022 s10).trans (by decide : (56022*56022)%114689=114688)
    rw [show 1024+1024=2048 by rfl] at eq
    exact eq
  have s12 : 257^4096%114689=1 := by
    have eq := (squareMod 257 114689 2048 114688 s11).trans (by decide : (114688*114688)%114689=1)
    rw [show 2048+2048=4096 by rfl] at eq
    exact eq
  exact ⟨s12, s11⟩

private theorem seedResidues319489 : 257^8192%319489=1%319489 ∧ 257^4096%319489=319489-1 := by
  have s0 : 257^1%319489=257 := by decide
  have s1 : 257^2%319489=66049 := by
    have eq := (squareMod 257 319489 1 257 s0).trans (by decide : (257*257)%319489=66049)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%319489=167595 := by
    have eq := (squareMod 257 319489 2 66049 s1).trans (by decide : (66049*66049)%319489=167595)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%319489=208590 := by
    have eq := (squareMod 257 319489 4 167595 s2).trans (by decide : (167595*167595)%319489=208590)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%319489=178635 := by
    have eq := (squareMod 257 319489 8 208590 s3).trans (by decide : (208590*208590)%319489=178635)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%319489=221394 := by
    have eq := (squareMod 257 319489 16 178635 s4).trans (by decide : (178635*178635)%319489=221394)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%319489=259323 := by
    have eq := (squareMod 257 319489 32 221394 s5).trans (by decide : (221394*221394)%319489=259323)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%319489=137186 := by
    have eq := (squareMod 257 319489 64 259323 s6).trans (by decide : (259323*259323)%319489=137186)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%319489=179562 := by
    have eq := (squareMod 257 319489 128 137186 s7).trans (by decide : (137186*137186)%319489=179562)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  have s9 : 257^512%319489=1453 := by
    have eq := (squareMod 257 319489 256 179562 s8).trans (by decide : (179562*179562)%319489=1453)
    rw [show 256+256=512 by rfl] at eq
    exact eq
  have s10 : 257^1024%319489=194275 := by
    have eq := (squareMod 257 319489 512 1453 s9).trans (by decide : (1453*1453)%319489=194275)
    rw [show 512+512=1024 by rfl] at eq
    exact eq
  have s11 : 257^2048%319489=262099 := by
    have eq := (squareMod 257 319489 1024 194275 s10).trans (by decide : (194275*194275)%319489=262099)
    rw [show 1024+1024=2048 by rfl] at eq
    exact eq
  have s12 : 257^4096%319489=319488 := by
    have eq := (squareMod 257 319489 2048 262099 s11).trans (by decide : (262099*262099)%319489=319488)
    rw [show 2048+2048=4096 by rfl] at eq
    exact eq
  have s13 : 257^8192%319489=1 := by
    have eq := (squareMod 257 319489 4096 319488 s12).trans (by decide : (319488*319488)%319489=1)
    rw [show 4096+4096=8192 by rfl] at eq
    exact eq
  exact ⟨s13, s12⟩

private theorem seedResidues124665857 : 257^16384%124665857=1%124665857 ∧ 257^8192%124665857=124665857-1 := by
  have s0 : 257^1%124665857=257 := by decide
  have s1 : 257^2%124665857=66049 := by
    have eq := (squareMod 257 124665857 1 257 s0).trans (by decide : (257*257)%124665857=66049)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%124665857=123831263 := by
    have eq := (squareMod 257 124665857 2 66049 s1).trans (by decide : (66049*66049)%124665857=123831263)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%124665857=39001777 := by
    have eq := (squareMod 257 124665857 4 123831263 s2).trans (by decide : (123831263*123831263)%124665857=39001777)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%124665857=105154404 := by
    have eq := (squareMod 257 124665857 8 39001777 s3).trans (by decide : (39001777*39001777)%124665857=105154404)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%124665857=58013600 := by
    have eq := (squareMod 257 124665857 16 105154404 s4).trans (by decide : (105154404*105154404)%124665857=58013600)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%124665857=72692684 := by
    have eq := (squareMod 257 124665857 32 58013600 s5).trans (by decide : (58013600*58013600)%124665857=72692684)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%124665857=40559587 := by
    have eq := (squareMod 257 124665857 64 72692684 s6).trans (by decide : (72692684*72692684)%124665857=40559587)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%124665857=45236414 := by
    have eq := (squareMod 257 124665857 128 40559587 s7).trans (by decide : (40559587*40559587)%124665857=45236414)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  have s9 : 257^512%124665857=81221045 := by
    have eq := (squareMod 257 124665857 256 45236414 s8).trans (by decide : (45236414*45236414)%124665857=81221045)
    rw [show 256+256=512 by rfl] at eq
    exact eq
  have s10 : 257^1024%124665857=18137499 := by
    have eq := (squareMod 257 124665857 512 81221045 s9).trans (by decide : (81221045*81221045)%124665857=18137499)
    rw [show 512+512=1024 by rfl] at eq
    exact eq
  have s11 : 257^2048%124665857=107859973 := by
    have eq := (squareMod 257 124665857 1024 18137499 s10).trans (by decide : (18137499*18137499)%124665857=107859973)
    rw [show 1024+1024=2048 by rfl] at eq
    exact eq
  have s12 : 257^4096%124665857=7368250 := by
    have eq := (squareMod 257 124665857 2048 107859973 s11).trans (by decide : (107859973*107859973)%124665857=7368250)
    rw [show 2048+2048=4096 by rfl] at eq
    exact eq
  have s13 : 257^8192%124665857=124665856 := by
    have eq := (squareMod 257 124665857 4096 7368250 s12).trans (by decide : (7368250*7368250)%124665857=124665856)
    rw [show 4096+4096=8192 by rfl] at eq
    exact eq
  have s14 : 257^16384%124665857=1 := by
    have eq := (squareMod 257 124665857 8192 124665856 s13).trans (by decide : (124665856*124665856)%124665857=1)
    rw [show 8192+8192=16384 by rfl] at eq
    exact eq
  exact ⟨s14, s13⟩

private theorem seedResidues163841 : 257^32768%163841=1%163841 ∧ 257^16384%163841=163841-1 := by
  have s0 : 257^1%163841=257 := by decide
  have s1 : 257^2%163841=66049 := by
    have eq := (squareMod 257 163841 1 257 s0).trans (by decide : (257*257)%163841=66049)
    rw [show 1+1=2 by rfl] at eq
    exact eq
  have s2 : 257^4%163841=39935 := by
    have eq := (squareMod 257 163841 2 66049 s1).trans (by decide : (66049*66049)%163841=39935)
    rw [show 2+2=4 by rfl] at eq
    exact eq
  have s3 : 257^8%163841=139772 := by
    have eq := (squareMod 257 163841 4 39935 s2).trans (by decide : (39935*39935)%163841=139772)
    rw [show 4+4=8 by rfl] at eq
    exact eq
  have s4 : 257^16%163841=138826 := by
    have eq := (squareMod 257 163841 8 139772 s3).trans (by decide : (139772*139772)%163841=138826)
    rw [show 8+8=16 by rfl] at eq
    exact eq
  have s5 : 257^32%163841=41446 := by
    have eq := (squareMod 257 163841 16 138826 s4).trans (by decide : (138826*138826)%163841=41446)
    rw [show 16+16=32 by rfl] at eq
    exact eq
  have s6 : 257^64%163841=61872 := by
    have eq := (squareMod 257 163841 32 41446 s5).trans (by decide : (41446*41446)%163841=61872)
    rw [show 32+32=64 by rfl] at eq
    exact eq
  have s7 : 257^128%163841=163260 := by
    have eq := (squareMod 257 163841 64 61872 s6).trans (by decide : (61872*61872)%163841=163260)
    rw [show 64+64=128 by rfl] at eq
    exact eq
  have s8 : 257^256%163841=9879 := by
    have eq := (squareMod 257 163841 128 163260 s7).trans (by decide : (163260*163260)%163841=9879)
    rw [show 128+128=256 by rfl] at eq
    exact eq
  have s9 : 257^512%163841=109246 := by
    have eq := (squareMod 257 163841 256 9879 s8).trans (by decide : (9879*9879)%163841=109246)
    rw [show 256+256=512 by rfl] at eq
    exact eq
  have s10 : 257^1024%163841=18553 := by
    have eq := (squareMod 257 163841 512 109246 s9).trans (by decide : (109246*109246)%163841=18553)
    rw [show 512+512=1024 by rfl] at eq
    exact eq
  have s11 : 257^2048%163841=147709 := by
    have eq := (squareMod 257 163841 1024 18553 s10).trans (by decide : (18553*18553)%163841=147709)
    rw [show 1024+1024=2048 by rfl] at eq
    exact eq
  have s12 : 257^4096%163841=61916 := by
    have eq := (squareMod 257 163841 2048 147709 s11).trans (by decide : (147709*147709)%163841=61916)
    rw [show 2048+2048=4096 by rfl] at eq
    exact eq
  have s13 : 257^8192%163841=39338 := by
    have eq := (squareMod 257 163841 4096 61916 s12).trans (by decide : (61916*61916)%163841=39338)
    rw [show 4096+4096=8192 by rfl] at eq
    exact eq
  have s14 : 257^16384%163841=163840 := by
    have eq := (squareMod 257 163841 8192 39338 s13).trans (by decide : (39338*39338)%163841=163840)
    rw [show 8192+8192=16384 by rfl] at eq
    exact eq
  have s15 : 257^32768%163841=1 := by
    have eq := (squareMod 257 163841 16384 163840 s14).trans (by decide : (163840*163840)%163841=1)
    rw [show 16384+16384=32768 by rfl] at eq
    exact eq
  exact ⟨s15, s14⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem core257LowValuations (P : Finset ℕ) (e : ℕ)
    (seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (noSquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q*q ∣ p+1) :
    e%64 ≠ 32 ∧ e%128 ≠ 64 ∧ e%256 ≠ 128 ∧ e%512 ≠ 256 ∧
      (19 ∉ P → e%1024 ≠ 512) := by
  have fromSeed q k r (hq : q.Prime) (h2 : q ≠ 2) (h257 : q ≠ 257)
      (cycle : 257^k%q = 1%q) (hd : 257^r%q = q-1) (he : e%k=r) : q ∈ P := by
    apply seed q hq h2 h257
    rw [Nat.add_comm]
    exact primeDivisorFromPeriodicResidue 257 q k r e hq.pos cycle hd he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have a := fromSeed 80897 64 32 (by norm_num) (by decide) (by decide) seedResidues80897.1 seedResidues80897.2 h
    have b := closed 97 (by decide) (by decide) (by decide) 80897 a (by decide)
    exact noSquare 7 (by decide) (by decide) (by decide) 97 b (by decide)
  · intro h
    have a := fromSeed 769 128 64 (by norm_num) (by decide) (by decide) seedResidues769.1 seedResidues769.2 h
    have b := closed 5 (by decide) (by decide) (by decide) 769 a (by decide)
    have c := closed 11 (by decide) (by decide) (by decide) 769 a (by decide)
    exact (by decide : (5 : ℕ) ≠ 11) (unique 3 (by decide) (by decide) (by decide) 5 b 11 c (by decide) (by decide))
  · intro h
    have a := fromSeed 7681 256 128 (by norm_num) (by decide) (by decide) seedResidues7681.1 seedResidues7681.2 h
    have b := closed 23 (by decide) (by decide) (by decide) 7681 a (by decide)
    have c := closed 167 (by decide) (by decide) (by decide) 7681 a (by decide)
    exact (by decide : (23 : ℕ) ≠ 167) (unique 3 (by decide) (by decide) (by decide) 23 b 167 c (by decide) (by decide))
  · intro h
    have a := fromSeed 25601 512 256 (by norm_num) (by decide) (by decide) seedResidues25601.1 seedResidues25601.2 h
    have b := closed 251 (by decide) (by decide) (by decide) 25601 a (by decide)
    exact noSquare 3 (by decide) (by decide) (by decide) 251 b (by decide)
  · intro h19 h
    have a := fromSeed 40961 1024 512 (by norm_num) (by decide) (by decide) seedResidues40961.1 seedResidues40961.2 h
    have b := closed 6827 (by norm_num) (by decide) (by decide) 40961 a (by decide)
    have c := closed 569 (by norm_num) (by decide) (by decide) 6827 b (by decide)
    exact h19 (closed 19 (by decide) (by decide) (by decide) 569 c (by decide))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
private theorem core257HigherGaps (P : Finset ℕ) (e : ℕ)
    (seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P)
    (closed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P)
    (unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p=r)
    (noSquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q*q ∣ p+1) :
    e%4096 ≠ 2048 ∧ e%8192 ≠ 4096 ∧ e%16384 ≠ 8192 ∧ e%32768 ≠ 16384 := by
  have fromSeed q k r (hq : q.Prime) (h2 : q ≠ 2) (h257 : q ≠ 257)
      (cycle : 257^k%q = 1%q) (hd : 257^r%q = q-1) (he : e%k=r) : q ∈ P := by
    apply seed q hq h2 h257
    rw [Nat.add_comm]
    exact primeDivisorFromPeriodicResidue 257 q k r e hq.pos cycle hd he
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have a := fromSeed 114689 4096 2048 (by norm_num) (by decide) (by decide) seedResidues114689.1 seedResidues114689.2 h
    have b := closed 5 (by decide) (by decide) (by decide) 114689 a (by decide)
    exact (by decide : (114689 : ℕ) ≠ 5)
      (unique 3 (by decide) (by decide) (by decide) 114689 a 5 b (by decide) (by decide))
  · intro h
    have a := fromSeed 319489 8192 4096 (by norm_num) (by decide) (by decide) seedResidues319489.1 seedResidues319489.2 h
    have b := closed 5 (by decide) (by decide) (by decide) 319489 a (by decide)
    have c := closed 743 (by norm_num) (by decide) (by decide) 319489 a (by decide)
    exact (by decide : (743 : ℕ) ≠ 5)
      (unique 3 (by decide) (by decide) (by decide) 743 c 5 b (by decide) (by decide))
  · intro h
    have a := fromSeed 124665857 16384 8192 (by norm_num) (by decide) (by decide) seedResidues124665857.1 seedResidues124665857.2 h
    exact noSquare 3 (by decide) (by decide) (by decide) 124665857 a (by decide)
  · intro h
    have a := fromSeed 163841 32768 16384 (by norm_num) (by decide) (by decide) seedResidues163841.1 seedResidues163841.2 h
    have b := closed 47 (by decide) (by decide) (by decide) 163841 a (by decide)
    exact (by decide : (163841 : ℕ) ≠ 47)
      (unique 3 (by decide) (by decide) (by decide) 163841 a 47 b (by decide) (by decide))

set_option maxHeartbeats 3000000 in
private theorem gapClasses (e : ℕ) (h0 : e%32=0) (g5 : e%64≠32) (g6 : e%128≠64)
    (g7 : e%256≠128) (g8 : e%512≠256) (g9 : e%1024≠512)
    (g11 : e%4096≠2048) (g12 : e%8192≠4096) (g13 : e%16384≠8192)
    (g14 : e%32768≠16384) : e%2048=1024 ∨ e%32768=0 := by
  have h5 : e%64=0 := by omega
  have h6 : e%128=0 := by omega
  have h7 : e%256=0 := by omega
  have h8 : e%512=0 := by omega
  have h9 : e%1024=0 := by omega
  by_cases h10 : e%2048=1024
  · exact Or.inl h10
  right
  have h10' : e%2048=0 := by omega
  have h11 : e%4096=0 := by omega
  have h12 : e%8192=0 := by omega
  have h13 : e%16384=0 := by omega
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n →
    5 ∣ n →
    7 ∣ n →
    ¬ 13 ∣ n →
    ¬ 19 ∣ n →
    31 ∣ n →
    61 ∣ n →
    padicValNat 2 n % 32 = 8 →
    n.factorization 257 % 2048 = 1024 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n →
    5 ∣ n →
    7 ∣ n →
    ¬ 13 ∣ n →
    ¬ 19 ∣ n →
    31 ∣ n →
    61 ∣ n →
    padicValNat 2 n % 32 = 8 →
    n.factorization 257 % 32768 = 0 → padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1.H1 := by
  rintro ⟨A, boundTen⟩ ⟨B, boundHigher⟩
  refine ⟨max A B, ?_⟩
  intro n hn hS he ha h24 h3 h5 h7 h13 h19 h31 h61 h32
  obtain ⟨h257, simple⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hP, balance⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨by norm_num, h257, hn.2.ne'⟩) (by decide) simple
  have hcore : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨closed, _, unique, _, _, noSquare, seed, _⟩ := facts hP hcore balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  let e := n.factorization 257
  have notCore {q : ℕ} (hq : q ≠ 257) : q ∉ ({257} : Finset ℕ) :=
    fun h => hq (Finset.mem_singleton.mp h)
  have hseed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 1 + 257^e → q ∈ P :=
    fun q hq h2 hc hd => seed q hq h2 (notCore hc) hd
  have hclosed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P :=
    fun q hq h2 hc => closed q hq h2 (notCore hc)
  have hunique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ∀ r ∈ P,
      q ∣ p+1 → q ∣ r+1 → p=r :=
    fun q hq h2 hc => unique q hq h2 (notCore hc)
  have hsquare : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q*q ∣ p+1 :=
    fun q hq h2 hc => noSquare q hq h2 (notCore hc)
  have h19' : 19 ∉ P := fun h =>
    h19 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1))
  obtain ⟨g5,g6,g7,g8,g9⟩ := core257LowValuations P e hseed hclosed hunique hsquare
  obtain ⟨g11,g12,g13,g14⟩ := core257HigherGaps P e hseed hclosed hunique hsquare
  rcases gapClasses e he g5 g6 g7 g8 (g9 h19') g11 g12 g13 g14 with ten | higher
  · exact (boundTen n hn hS ha h24 h3 h5 h7 h13 h19 h31 h61 h32 ten).trans (Nat.le_max_left _ _)
  · exact (boundHigher n hn hS ha h24 h3 h5 h7 h13 h19 h31 h61 h32 higher).trans (Nat.le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H1_R1
