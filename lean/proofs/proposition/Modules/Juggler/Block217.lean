import Juggler.Descent

namespace Juggler.Block217

private theorem checked1 : oddBlock 11 1777665 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1779713 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1781761 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1783809 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1777665 ≤ i) (hi : i < 1785857) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1781761
  ·
    by_cases cut1_2 : i < 1779713
    ·
      exact oddBlockSound 11 1777665 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1779713 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1783809
    ·
      exact oddBlockSound 11 1781761 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1783809 checked4 i (by omega) (by omega)

end Juggler.Block217
