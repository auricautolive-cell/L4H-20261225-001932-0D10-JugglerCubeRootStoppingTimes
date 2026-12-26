import Juggler.Descent

namespace Juggler.Block233

private theorem checked1 : oddBlock 11 1908737 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1910785 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1912833 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1914881 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1908737 ≤ i) (hi : i < 1916929) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1912833
  ·
    by_cases cut1_2 : i < 1910785
    ·
      exact oddBlockSound 11 1908737 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1910785 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1914881
    ·
      exact oddBlockSound 11 1912833 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1914881 checked4 i (by omega) (by omega)

end Juggler.Block233
