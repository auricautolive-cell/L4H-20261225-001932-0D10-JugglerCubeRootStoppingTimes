import Juggler.Descent

namespace Juggler.Block214

private theorem checked1 : oddBlock 11 1753089 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1755137 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1757185 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1759233 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1753089 ≤ i) (hi : i < 1761281) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1757185
  ·
    by_cases cut1_2 : i < 1755137
    ·
      exact oddBlockSound 11 1753089 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1755137 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1759233
    ·
      exact oddBlockSound 11 1757185 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1759233 checked4 i (by omega) (by omega)

end Juggler.Block214
