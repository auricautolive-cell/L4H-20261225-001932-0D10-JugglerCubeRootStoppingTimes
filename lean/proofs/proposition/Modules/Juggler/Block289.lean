import Juggler.Descent

namespace Juggler.Block289

private theorem checked1 : oddBlock 11 2367489 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2369537 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2371585 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2373633 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2367489 ≤ i) (hi : i < 2375681) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2371585
  ·
    by_cases cut1_2 : i < 2369537
    ·
      exact oddBlockSound 11 2367489 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2369537 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2373633
    ·
      exact oddBlockSound 11 2371585 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2373633 checked4 i (by omega) (by omega)

end Juggler.Block289
