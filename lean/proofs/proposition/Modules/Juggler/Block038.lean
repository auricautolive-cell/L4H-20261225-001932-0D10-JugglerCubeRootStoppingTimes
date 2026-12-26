import Juggler.Descent

namespace Juggler.Block038

private theorem checked1 : oddBlock 11 311297 = true := by decide +kernel
private theorem checked2 : oddBlock 11 313345 = true := by decide +kernel
private theorem checked3 : oddBlock 11 315393 = true := by decide +kernel
private theorem checked4 : oddBlock 11 317441 = true := by decide +kernel

theorem covered (i : Nat) (lo : 311297 ≤ i) (hi : i < 319489) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 315393
  ·
    by_cases cut1_2 : i < 313345
    ·
      exact oddBlockSound 11 311297 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 313345 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 317441
    ·
      exact oddBlockSound 11 315393 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 317441 checked4 i (by omega) (by omega)

end Juggler.Block038
