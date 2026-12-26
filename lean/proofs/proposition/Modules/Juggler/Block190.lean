import Juggler.Descent

namespace Juggler.Block190

private theorem checked1 : oddBlock 11 1556481 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1558529 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1560577 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1562625 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1556481 ≤ i) (hi : i < 1564673) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1560577
  ·
    by_cases cut1_2 : i < 1558529
    ·
      exact oddBlockSound 11 1556481 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1558529 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1562625
    ·
      exact oddBlockSound 11 1560577 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1562625 checked4 i (by omega) (by omega)

end Juggler.Block190
