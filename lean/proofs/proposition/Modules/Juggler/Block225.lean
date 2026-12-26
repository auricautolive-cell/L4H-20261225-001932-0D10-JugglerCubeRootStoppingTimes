import Juggler.Descent

namespace Juggler.Block225

private theorem checked1 : oddBlock 11 1843201 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1845249 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1847297 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1849345 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1843201 ≤ i) (hi : i < 1851393) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1847297
  ·
    by_cases cut1_2 : i < 1845249
    ·
      exact oddBlockSound 11 1843201 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1845249 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1849345
    ·
      exact oddBlockSound 11 1847297 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1849345 checked4 i (by omega) (by omega)

end Juggler.Block225
