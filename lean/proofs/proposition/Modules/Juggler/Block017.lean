import Juggler.Descent

namespace Juggler.Block017

private theorem checked1 : oddBlock 11 139265 = true := by decide +kernel
private theorem checked2 : oddBlock 11 141313 = true := by decide +kernel
private theorem checked3 : oddBlock 11 143361 = true := by decide +kernel
private theorem checked4 : oddBlock 11 145409 = true := by decide +kernel

theorem covered (i : Nat) (lo : 139265 ≤ i) (hi : i < 147457) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 143361
  ·
    by_cases cut1_2 : i < 141313
    ·
      exact oddBlockSound 11 139265 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 141313 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 145409
    ·
      exact oddBlockSound 11 143361 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 145409 checked4 i (by omega) (by omega)

end Juggler.Block017
