import Juggler.Descent

namespace Juggler.Block310

private theorem checked1 : oddBlock 11 2539521 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2541569 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2543617 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2545665 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2539521 ≤ i) (hi : i < 2547713) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2543617
  ·
    by_cases cut1_2 : i < 2541569
    ·
      exact oddBlockSound 11 2539521 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2541569 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2545665
    ·
      exact oddBlockSound 11 2543617 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2545665 checked4 i (by omega) (by omega)

end Juggler.Block310
