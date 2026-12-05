import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1
-- Credit: @uchiha-asha

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1.H2 := fun n hn => Mandelbrot.multibrotSet_eq hn
