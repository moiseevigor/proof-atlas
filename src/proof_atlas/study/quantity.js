  byId('quantityBlock')?.remove()
  const prompt=data.quantities[current]
  if(prompt){
    const block=document.createElement('div')
    block.id='quantityBlock'
    byId('citation').after(block)
    add(block,'label',prompt).htmlFor='quantity'
    const field=add(block,'textarea','')
    Object.assign(field,{id:'quantity',rows:1,required:true,maxLength:64,value:answer.quantity??''})
    add(block,'small','').textContent='Decimal or ? if unsure'
    field.oninput=()=>{
      const text=field.value.trim()
      answer.quantity=text
      field.setCustomValidity(!text || text==='?' || /^-?[0-9]+([.,][0-9]+)?$/.test(text)
        ? '' : 'Use a decimal number without units, or ? if unsure.')
      if(!text && field.value)field.setCustomValidity('Enter a number or ? if unsure.')
    }
    field.oninput()
  }
