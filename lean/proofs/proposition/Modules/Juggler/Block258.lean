import Juggler.Descent

namespace Juggler.Block258

private theorem checked1 : oddBlock 11 2113537 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2115585 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2117633 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2119681 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2113537 ≤ i) (hi : i < 2121729) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2117633
  ·
    by_cases cut1_2 : i < 2115585
    ·
      exact oddBlockSound 11 2113537 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2115585 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2119681
    ·
      exact oddBlockSound 11 2117633 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2119681 checked4 i (by omega) (by omega)

end Juggler.Block258
