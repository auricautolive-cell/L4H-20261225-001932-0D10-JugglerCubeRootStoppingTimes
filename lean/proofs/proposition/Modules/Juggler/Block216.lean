import Juggler.Descent

namespace Juggler.Block216

private theorem checked1 : oddBlock 11 1769473 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1771521 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1773569 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1775617 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1769473 ≤ i) (hi : i < 1777665) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1773569
  ·
    by_cases cut1_2 : i < 1771521
    ·
      exact oddBlockSound 11 1769473 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1771521 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1775617
    ·
      exact oddBlockSound 11 1773569 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1775617 checked4 i (by omega) (by omega)

end Juggler.Block216
