import Juggler.Descent

namespace Juggler.Block232

private theorem checked1 : oddBlock 11 1900545 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1902593 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1904641 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1906689 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1900545 ≤ i) (hi : i < 1908737) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1904641
  ·
    by_cases cut1_2 : i < 1902593
    ·
      exact oddBlockSound 11 1900545 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1902593 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1906689
    ·
      exact oddBlockSound 11 1904641 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1906689 checked4 i (by omega) (by omega)

end Juggler.Block232
