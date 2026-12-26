import Juggler.Descent

namespace Juggler.Block079

private theorem checked1 : oddBlock 11 647169 = true := by decide +kernel
private theorem checked2 : oddBlock 11 649217 = true := by decide +kernel
private theorem checked3 : oddBlock 11 651265 = true := by decide +kernel
private theorem checked4 : oddBlock 11 653313 = true := by decide +kernel

theorem covered (i : Nat) (lo : 647169 ≤ i) (hi : i < 655361) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 651265
  ·
    by_cases cut1_2 : i < 649217
    ·
      exact oddBlockSound 11 647169 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 649217 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 653313
    ·
      exact oddBlockSound 11 651265 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 653313 checked4 i (by omega) (by omega)

end Juggler.Block079
