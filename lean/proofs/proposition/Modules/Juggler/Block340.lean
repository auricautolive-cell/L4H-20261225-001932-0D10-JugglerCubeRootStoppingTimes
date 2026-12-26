import Juggler.Descent

namespace Juggler.Block340

private theorem checked1 : oddBlock 11 2785281 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2787329 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2789377 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2791425 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2785281 ≤ i) (hi : i < 2793473) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2789377
  ·
    by_cases cut1_2 : i < 2787329
    ·
      exact oddBlockSound 11 2785281 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2787329 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2791425
    ·
      exact oddBlockSound 11 2789377 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2791425 checked4 i (by omega) (by omega)

end Juggler.Block340
