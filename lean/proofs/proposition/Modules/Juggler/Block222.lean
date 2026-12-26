import Juggler.Descent

namespace Juggler.Block222

private theorem checked1 : oddBlock 11 1818625 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1820673 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1822721 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1824769 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1818625 ≤ i) (hi : i < 1826817) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1822721
  ·
    by_cases cut1_2 : i < 1820673
    ·
      exact oddBlockSound 11 1818625 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1820673 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1824769
    ·
      exact oddBlockSound 11 1822721 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1824769 checked4 i (by omega) (by omega)

end Juggler.Block222
