import Juggler.Descent

namespace Juggler.Block053

private theorem checked1 : oddBlock 11 434177 = true := by decide +kernel
private theorem checked2 : oddBlock 11 436225 = true := by decide +kernel
private theorem checked3 : oddBlock 11 438273 = true := by decide +kernel
private theorem checked4 : oddBlock 11 440321 = true := by decide +kernel

theorem covered (i : Nat) (lo : 434177 ≤ i) (hi : i < 442369) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 438273
  ·
    by_cases cut1_2 : i < 436225
    ·
      exact oddBlockSound 11 434177 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 436225 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 440321
    ·
      exact oddBlockSound 11 438273 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 440321 checked4 i (by omega) (by omega)

end Juggler.Block053
