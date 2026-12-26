import Juggler.Descent

namespace Juggler.Block226

private theorem checked1 : oddBlock 11 1851393 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1853441 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1855489 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1857537 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1851393 ≤ i) (hi : i < 1859585) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1855489
  ·
    by_cases cut1_2 : i < 1853441
    ·
      exact oddBlockSound 11 1851393 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1853441 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1857537
    ·
      exact oddBlockSound 11 1855489 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1857537 checked4 i (by omega) (by omega)

end Juggler.Block226
