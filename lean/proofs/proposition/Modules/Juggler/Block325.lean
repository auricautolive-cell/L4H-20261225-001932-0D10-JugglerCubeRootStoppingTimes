import Juggler.Descent

namespace Juggler.Block325

private theorem checked1 : oddBlock 11 2662401 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2664449 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2666497 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2668545 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2662401 ≤ i) (hi : i < 2670593) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2666497
  ·
    by_cases cut1_2 : i < 2664449
    ·
      exact oddBlockSound 11 2662401 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2664449 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2668545
    ·
      exact oddBlockSound 11 2666497 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2668545 checked4 i (by omega) (by omega)

end Juggler.Block325
