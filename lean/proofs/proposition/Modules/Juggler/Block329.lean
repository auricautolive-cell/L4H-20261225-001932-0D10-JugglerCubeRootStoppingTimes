import Juggler.Descent

namespace Juggler.Block329

private theorem checked1 : oddBlock 11 2695169 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2697217 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2699265 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2701313 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2695169 ≤ i) (hi : i < 2703361) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2699265
  ·
    by_cases cut1_2 : i < 2697217
    ·
      exact oddBlockSound 11 2695169 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2697217 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2701313
    ·
      exact oddBlockSound 11 2699265 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2701313 checked4 i (by omega) (by omega)

end Juggler.Block329
