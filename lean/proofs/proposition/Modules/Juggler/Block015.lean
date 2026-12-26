import Juggler.Descent

namespace Juggler.Block015

private theorem checked1 : oddBlock 11 122881 = true := by decide +kernel
private theorem checked2 : oddBlock 11 124929 = true := by decide +kernel
private theorem checked3 : oddBlock 11 126977 = true := by decide +kernel
private theorem checked4 : oddBlock 11 129025 = true := by decide +kernel

theorem covered (i : Nat) (lo : 122881 ≤ i) (hi : i < 131073) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 126977
  ·
    by_cases cut1_2 : i < 124929
    ·
      exact oddBlockSound 11 122881 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 124929 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 129025
    ·
      exact oddBlockSound 11 126977 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 129025 checked4 i (by omega) (by omega)

end Juggler.Block015
