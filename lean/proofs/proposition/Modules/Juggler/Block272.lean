import Juggler.Descent

namespace Juggler.Block272

private theorem checked1 : oddBlock 11 2228225 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2230273 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2232321 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2234369 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2228225 ≤ i) (hi : i < 2236417) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2232321
  ·
    by_cases cut1_2 : i < 2230273
    ·
      exact oddBlockSound 11 2228225 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2230273 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2234369
    ·
      exact oddBlockSound 11 2232321 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2234369 checked4 i (by omega) (by omega)

end Juggler.Block272
