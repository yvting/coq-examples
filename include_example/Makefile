COQINCLUDES=-R r1 tst.r1
COQC=coqc $(COQINCLUDES)
COQDEP=coqdep $(COQINCLUDES)

# VPATH defines the paths the target and prerequisites will be searched for
VPATH=r1/r2

FILES=cstr.v tst.v

all : 
	@test -f .depend || $(MAKE) .depend
	$(MAKE) proof
	@echo "Done."

# Generate the dependency file using coqdep.
# Notice that the automatic variable $^ will be expanded to full
# names of the prerequisites obtained from searching
.depend : $(FILES)
	@echo "Files $(FILES:.v=.vo)"
	$(COQDEP) $^ > .depend

proof : $(FILES:.v=.vo)

# The actual rule for compilation. Notice that the use of automatic
# variable $* to obtain a stem of the file to be compiled
%.vo : %.v
	$(COQC) $*.v

# Include the dependency rules. Remember to put this after
# the regular rules so that it does not get executed first
-include .depend

.PHONY : clean

clean :
	rm *.vo $(VPATH)/*.vo *.glob $(VPATH)/*.glob .depend


