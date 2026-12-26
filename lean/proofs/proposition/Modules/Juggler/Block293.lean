import Juggler.Descent

namespace Juggler.Block293

private theorem checked1 : oddBlock 11 2400257 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2402305 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2404353 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2406401 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2400257 ≤ i) (hi : i < 2408449) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2404353
  ·
    by_cases cut1_2 : i < 2402305
    ·
      exact oddBlockSound 11 2400257 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2402305 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2406401
    ·
      exact oddBlockSound 11 2404353 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2406401 checked4 i (by omega) (by omega)

end Juggler.Block293
