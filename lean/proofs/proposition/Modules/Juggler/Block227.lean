import Juggler.Descent

namespace Juggler.Block227

private theorem checked1 : oddBlock 11 1859585 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1861633 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1863681 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1865729 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1859585 ≤ i) (hi : i < 1867777) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1863681
  ·
    by_cases cut1_2 : i < 1861633
    ·
      exact oddBlockSound 11 1859585 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1861633 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1865729
    ·
      exact oddBlockSound 11 1863681 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1865729 checked4 i (by omega) (by omega)

end Juggler.Block227
