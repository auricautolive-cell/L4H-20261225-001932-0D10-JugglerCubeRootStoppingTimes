import Juggler.Descent

namespace Juggler.Block371

private theorem checked1 : oddBlock 11 3039233 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3041281 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3043329 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3045377 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3039233 ≤ i) (hi : i < 3047425) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3043329
  ·
    by_cases cut1_2 : i < 3041281
    ·
      exact oddBlockSound 11 3039233 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3041281 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3045377
    ·
      exact oddBlockSound 11 3043329 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3045377 checked4 i (by omega) (by omega)

end Juggler.Block371
